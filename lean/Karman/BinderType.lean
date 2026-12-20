import Lean.Elab.SyntheticMVars
import Lean.Meta.Basic

namespace Karman.Wake

open Lean Meta Elab Term in
/-- Splice the full type of an explicit argument from an earlier declaration.
The kernel sees exactly the original expression. No abbreviation, proposition
or extra declaration is inserted into the statement. -/
elab "binder_type% " arg:ident " in " f:term : term => do
  let e ← elabTerm f none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars (← inferType e)
  forallTelescope ty fun xs _ => do
    for x in xs do
      if (← x.fvarId!.getDecl).userName == arg.getId then
        let t ← inferType x
        for y in xs do
          if t.containsFVar y.fvarId! then
            throwError "binder type depends on an unsupplied argument {y}"
        return t
    throwError "unknown binder {arg}"

end Karman.Wake
