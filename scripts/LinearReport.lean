import TsumugiTest.Targets

/-!
Read the elaborated binders, including instance arguments invisible at a call site.
Keep this script outside module mode so that private lemmas are also available.
The flags summarize outer inputs only. They do not certify logical minimality.
-/
open Lean

private def flags (ty : Expr) : List String :=
  match ty with
  | .forallE _ dom body bi =>
    let tail := flags body
    let head := dom.consumeMData.getAppFn.constName?.getD .anonymous
    if bi.isInstImplicit || #[`Tsumugi.EM, `Tsumugi.UniqueChoice, `DecidableEq,
        `Decidable, `DecidablePred].contains head then
      let tag := if head == .anonymous then "instance-function" else
        (toString head).replace "Tsumugi." ""
      tag :: tail
    else tail
  | _ => []

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut rows : Array String := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Tsumugi.Linear).isPrefixOf mod do continue
    for name in data.constNames do
      let some (.thmInfo t) := (env.setExporting false).checked.get.find? name
        | continue
      let user := (privateToUserName? name).getD name
      if user.isInternal then continue
      let tags := String.intercalate "," (flags t.type)
      let axs ← collectAxioms name
      let ax := String.intercalate "," (axs.toList.map toString)
      rows := rows.push s!"{mod}|{user}|{tags}|{ax}"
  if rows.isEmpty then throwError "No linear algebra theorems"
  for row in rows.qsort (· < ·) do
    IO.println s!"LR!{row}"
