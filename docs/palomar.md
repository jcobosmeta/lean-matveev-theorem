# Submitting to the Palomar registry

[Palomar](https://palomar-registry.org) is a public registry of Lean-verified results. This page says what is ready
for a submission, what is not, and how to submit. **Nothing has been submitted.** Registration is permanent and
public, and it is the author's decision.

The rules are in Palomar's [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and [specification](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/docs/specification.md), read on 2026-12-22.
Where this page disagrees with them, they are right.

## Ready

* **Module system.** Palomar requires every `.lean` file to use Lean's module system and to have at most 10,000
  lines. All of ours do now. The port changed imports, and in two files a `fun_prop` call became an explicit term.
  No statement changed.
* **Challenge and Solution.** [`MatveevChallenge.lean`](../MatveevChallenge.lean) imports only Mathlib and states
  the two theorems, with `sorry` as proofs. [`MatveevSolution.lean`](../MatveevSolution.lean) proves the same
  statements from the library. Both are outside the default build. The names start with `Matveev` because Palomar
  refuses a module whose name also exists in a dependency.
* **[`comparator.json`](../comparator.json)**, with only the three standard axioms.
  `lake comparator` (the version in Lean v4.36.0, in its `bwrap` sandbox) accepted the pair on 2026-12-22: same
  statements, only those axioms, and Lean's kernel accepts the proof.
* **[`formalization.yaml`](../formalization.yaml)**, complete except for the questions below. It is valid for the
  v0.4 schema.
* **Palomar's preparation step** (`verify_submission.py prepare`, run here on the pushed commit `b01ce67`) found
  no errors and no warnings. It checks the metadata, the licence, the dependencies and the module headers.
  It builds nothing.
* **The audit** now reads the proofs with `import all`, because a plain `import` no longer brings them. It was tested
  with a private `sorry`, a public `sorry`, a private axiom and an incomplete import list. It caught all four.

## Not ready

* **The questions below.** The file has them as comments marked "QUESTION FOR THE AUTHOR".
* **The second proof checker may not finish.** Palomar requires that `con-ron` accept the proof, as well as Lean's
  kernel. On
  2026-12-22 we ran the version that they use (from Lean v4.37.0-rc2), with their options, on a 16 GB machine. It
  checked at least 76,902 of 82,109 declarations in 48 seconds, and was later killed for lack of memory, at 13.7 GB. It
  rejected nothing. `Matveev.RS12.check_weights`, a kernel computation with numbers of about 10 million bits, is
  probably the reason: alone, it had used 7.5 GB and was not finished when we stopped it after 95 seconds.
  Palomar's machine has 32 GB, and we do not know whether that is enough. If it is not, the submission stops
  without a verdict, and they look at it by hand. The alternative is to split that computation into smaller ones,
  which is new proof work and has not been tried.
* **Palomar's full check has not been run.** It is a GitHub workflow of theirs, and their instructions say to run it
  before submitting. A local Comparator run does not replace it.
* **Lean version.** We are on v4.36.0. Palomar accepts it, but it guarantees the web page of the statement only for
  newer versions (v4.37.0 and later on 2026-12-22). For v4.36.0 it is best effort.

## Questions for the author

1. Authors: `CITATION.cff` also lists "The lean-matveev-theorem contributors". Palomar wants the names of
   people. Is there anybody besides Javier Cobos del Álamo to name?
2. Are you the responsible maintainer? And will you declare to Palomar that you are a responsible author or
   maintainer? They record that answer permanently.
3. Which Claude versions wrote the code, and with which tool? The co-author lines in the git history name some
   versions, but the history before the first public commit is not in the repository. Were other AI models or tools used?
4. What did you do yourself: the choice of the theorem, the plan, the reading of the sources, checks of statements?
5. Did you, or any other person, check the two statements against the papers? The file now says that only AI
   models did (`review.status: agent-reviewed`).
6. Have you been in contact with Bugeaud, Mignotte, Siksek or Matveev about this?

## What is already in the registry

Searched on 2026-12-22, through `https://data.palomar-registry.org/api/v1/results?q=...`, for Matveev, Baker, linear forms
in logarithms, logarithmic forms, Wüstholz, Gelfond, Lindemann, transcendence, Diophantine approximation, Thue,
unit equation and Philippon. The search reads titles and abstracts, so something could have been missed.

* **Nothing on Matveev's theorem**, and no explicit lower bound for linear forms in logarithms. The only result for
  "Matveev" is about another Matveev (Burns–Matveev, Lorentzian geometry).
* The closest is Carlo Perassi's *Baker's theorem on linear forms in logarithms*,
  PALOMAR-2026-12-04-000041. It is qualitative: its abstract says that it states no lower bound. Palomar's reviewers may
  compare the two, and `formalization.yaml` cites it.
* Also by Perassi: the six exponentials theorem (PALOMAR-2026-11-22-000020) and the four exponentials theorem in
  transcendence degree one (PALOMAR-2026-11-28-000054).

This is not a claim of priority. [`related-work.md`](related-work.md) lists explicit bounds proved elsewhere.

## How to submit

1. Answer the questions in `formalization.yaml` and remove the comments that ask them. Merge the branch.
2. Note the full SHA of the commit to submit (`git rev-parse HEAD`). Everything below is about that commit.
3. Run Palomar's workflow on it, from a branch of this repository. The job to copy is in
   [their instructions](https://submit.palomar-registry.org/llms.txt), under "Mechanical preflight". Use
   `comparator_config_path: comparator.json`, and put the same commit of `PalomarSubmission` in both places. Go on
   only if the report says `status: pass`. If it fails only for lack of memory or time, they say that you may submit
   anyway.
4. Open <https://submit.palomar-registry.org> and sign in with GitHub. Give the repository
   `jcobosmeta/lean-matveev-theorem`, the commit SHA, the path `comparator.json`, and your relationship to the
   project (question 2). From this moment the repository, the commit and the verification logs are public.
5. Wait for the verification and the AI review. The review is private: Palomar does not publish it unless you register.
6. Read the review. Only then decide whether to register. **Registering is the permanent step**: it publishes the review,
   copies the source to Palomar's archive and gives the result an identifier. Until then you can withdraw.

A later version (for example after a Mathlib update) goes in under the same identifier.

## When the library changes

* A new module needs a line in `Matveev.lean` and an `import all` line in `MatveevAudit.lean`. The build fails without
  the second.
* If `Matveev/Statement.lean` ever changes, the Challenge and the Solution have to change with it.
* To repeat the Comparator check (it needs `bubblewrap`): `lake comparator`.
