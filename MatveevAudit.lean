module

import Matveev
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Audit

Checks, on every build, the claims that the README makes about `sorry` and axioms. If one of them
becomes false, this file fails to compile. It proves nothing.

* No declaration of the library contains `sorry` (`citedResults` is empty since 2026-12-01).
* The library declares no axioms.
* `standardOnly`: these theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Matveev's
  theorem is among them.

A module that imports `Matveev` sees its theorems without their proofs, and Lean shows them as axioms. So
the first two checks load the compiled library again, with everything private in it (`fullEnv`).
`MatveevChallenge.lean`, which has two `sorry`s on purpose, is not part of the library: see there.
-/

open Lean Elab Command

namespace MatveevAudit

/-- The results that are cited from the literature: stated, with `sorry` as proof. There are none left. -/
meta def citedResults : List Name :=
  []

/-- Theorems that must depend on the standard axioms only. -/
meta def standardOnly : List Name :=
  [-- Matveev's theorem
    ``Matveev.matveev, ``Matveev.matveev_real, ``Matveev.matveev_real_signed,
    -- consequences of Matveev's theorem (and of Theorem 2.2, from which it is proved)
    ``Matveev.matveev_additive, ``Matveev.bakerWustholz, ``Matveev.matveev_rat,
    ``Matveev.unit_lower_bound, ``Matveev.prime_lower_bound, ``Matveev.two_pow_lower_bound,
    ``Matveev.matveev_lower_bound_rat_const,
    -- Baker's theorem
    ``Matveev.Baker.baker, ``Matveev.Baker.baker_effective,
    -- formerly cited results
    ``Matveev.blichfeldt_count, ``Matveev.logHeight₁_ringHom, ``Matveev.wLen_ringHom,
    ``Matveev.interp_bound, ``Matveev.lemma161_small_circle, ``Matveev.kummer_sqrt_indep,
    ``Matveev.matveev_lemma81, ``Matveev.rosser_schoenfeld_psi, ``Matveev.matveev1_lemma51,
    ``Matveev.masser_discr, ``Matveev.matveev_lemma131, ``Matveev.matveev_53,
    ``Matveev.matveev_prop51_index, ``Matveev.matveev_prop51, ``Matveev.matveev_small_relations,
    ``Matveev.matveev_prop192,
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
    ``Matveev.Zero.main, ``Matveev.ZeroShort.exists_short, ``Matveev.ZeroShort.factorial_mul_det,
    ``Matveev.exists_int_vec_lt, ``Matveev.norm_det_le_prod, ``Matveev.SiegelBV.siegel_indep,
    ``Matveev.DiscHeight.log_discr_le, ``Matveev.HeightBaseChange.mulHeight₁_algebraMap,
    ``Matveev.exists_ne_zero_int_vec_sum_eq_zero, ``Matveev.LcmHasse.lcm_pow_mul_hasseDeriv,
    ``Matveev.InterpFormula.circle_eq_sum, ``Matveev.norm_le_of_zeros,
    ``Matveev.natCast_le_analyticOrderAt_iff_iteratedDeriv, ``Matveev.PackedCheck.check_sound]

/-- The axioms of Lean and Mathlib. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations of the modules `Matveev.*`. -/
meta def ownDecls (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Matveev then
      out := out ++ d.constNames
  return out

/-- The compiled library with its proofs and private declarations. -/
meta def fullEnv : IO Environment :=
  importModules #[{ module := `Matveev }] {} (level := .private)

run_cmd do
  let env ← fullEnv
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

end MatveevAudit
