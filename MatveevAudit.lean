import Matveev
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Audit

Checks, on every build, the claims that the README makes about `sorry` and axioms. If one of them
becomes false, this file fails to compile. It proves nothing.

* `citedResults` are exactly the declarations of the library whose own proof contains `sorry`. When
  one of them is proved, remove it here and update the README and `docs/`.
* The library declares no axioms.
* `standardOnly`: these theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
* `conditional`: these theorems depend on the same axioms and on `sorryAx`, through `citedResults`.
-/

open Lean Elab Command

namespace MatveevAudit

/-- The results that are cited from the literature: stated, with `sorry` as proof. -/
def citedResults : List Name :=
  [``Matveev.matveev_prop192]

/-- Theorems that must depend on the standard axioms only. -/
def standardOnly : List Name :=
  [-- Baker's theorem
    ``Matveev.Baker.baker, ``Matveev.Baker.baker_effective,
    -- formerly cited results
    ``Matveev.blichfeldt_count, ``Matveev.logHeight₁_ringHom, ``Matveev.wLen_ringHom,
    ``Matveev.interp_bound, ``Matveev.lemma161_small_circle, ``Matveev.kummer_sqrt_indep,
    ``Matveev.matveev_lemma81, ``Matveev.rosser_schoenfeld_psi, ``Matveev.matveev1_lemma51,
    ``Matveev.masser_discr, ``Matveev.matveev_lemma131, ``Matveev.matveev_53,
    ``Matveev.matveev_prop51_index, ``Matveev.matveev_prop51, ``Matveev.matveev_small_relations,
    -- other reusable results (`docs/RESULTS.md`)
    ``Matveev.trivial_lower_bound, ``Matveev.logHeight₁_aeval_le,
    ``Matveev.SectionVolume.volume_mono_ray, ``Matveev.SectionVolume.volume_small_ge,
    ``Matveev.DiscHeight.norm_det_sq_le, ``Matveev.DiscHeight.exists_discr_le,
    ``Matveev.MahlerBound.need_le_logHeight, ``Matveev.MahlerDet.discr_sq_mul_le,
    ``Matveev.SmallDegree.pow_eq_one_of_small, ``Matveev.InterpDet.interp_det,
    ``Matveev.FracLattice.eq_zero_of_null, ``Matveev.FracLattice.relIndex_ne_zero,
    ``Matveev.SuccMinima.exists_minima, ``Matveev.SmallKernel.small_kernel,
    ``Matveev.LogSpace.le_norm_vec_sq, ``Matveev.CohenMacaulay.isWeaklyRegular_of_parameters,
    ``Matveev.Zero.Tower.exists_stall, ``Matveev.Zero.Tower.Stall.exists_regular,
    ``Matveev.exists_int_vec_lt, ``Matveev.norm_det_le_prod, ``Matveev.SiegelBV.siegel_indep,
    ``Matveev.DiscHeight.log_discr_le, ``Matveev.HeightBaseChange.mulHeight₁_algebraMap,
    ``Matveev.exists_ne_zero_int_vec_sum_eq_zero, ``Matveev.LcmHasse.lcm_pow_mul_hasseDeriv,
    ``Matveev.InterpFormula.circle_eq_sum, ``Matveev.norm_le_of_zeros,
    ``Matveev.natCast_le_analyticOrderAt_iff_iteratedDeriv, ``Matveev.PackedCheck.check_sound]

/-- Theorems that depend on `citedResults`. -/
def conditional : List Name :=
  [``Matveev.matveev, ``Matveev.matveev_real, ``Matveev.matveev_real_signed]

/-- The axioms of Lean and Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations of the modules `Matveev.*`. -/
def ownDecls (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Matveev then
      out := out ++ d.constNames
  return out

run_cmd do
  let env ← getEnv
  let decls := ownDecls env
  if decls.size < 1000 then
    throwError "the audit found only {decls.size} declarations, so it is not looking at the library"
  let mut direct : Array Name := #[]
  for n in decls do
    let some c := env.find? n | throwError "unknown declaration {n}"
    if c matches .axiomInfo _ then
      throwError "{n} is an axiom"
    let some v := c.value? (allowOpaque := true) | continue
    if v.getUsedConstants.contains ``sorryAx || c.type.getUsedConstants.contains ``sorryAx then
      direct := direct.push n
  let missing := citedResults.filter (!direct.contains ·)
  let extra := direct.toList.filter (!citedResults.contains ·)
  unless missing.isEmpty do
    throwError "listed as cited, but proved: {missing}"
  unless extra.isEmpty do
    throwError "not listed as cited, but contain sorry: {extra}"

run_cmd do
  for n in standardOnly do
    let ax ← collectAxioms n
    unless ax.all (standardAxioms.contains ·) do
      throwError "{n} depends on {ax}"
  for n in conditional do
    let ax ← collectAxioms n
    unless ax.all ((``sorryAx :: standardAxioms).contains ·) do
      throwError "{n} depends on {ax}"
    unless ax.contains ``sorryAx do
      throwError "{n} no longer depends on sorry: move it to `standardOnly`"

end MatveevAudit
