import Ochevidnost.Morphology
import Ochevidnost.Tooth
import Ochevidnost.Fidelity
import Ochevidnost.Syntax
import Ochevidnost.SyntaxTests
import Ochevidnost.Elab
import Ochevidnost.Engine
import Ochevidnost.Probe
import Ochevidnost.Refute
import Ochevidnost.InfoEnv.Analysis
import Ochevidnost.KolmogorovFominCh1S1Verbatim
import Ochevidnost.KolmogorovFominCh2S1Frontier
import Ochevidnost.KolmogorovFominCh2S1Heldout
import Ochevidnost.KourovkaRu
import Ochevidnost.KourovkaEn
import Ochevidnost.KourovkaInterlingua
import Ochevidnost.KourovkaElab
import Ochevidnost.KourovkaEndToEnd
import Ochevidnost.ArnoldRu
import Ochevidnost.Spike.NativeElabSpike

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let prefixes := #[`Ochevidnost, `ArnoldRu, `KourovkaRu, `KourovkaEn,
    `KourovkaInterlingua, `KourovkaElab, `«КолмогоровФомин»]
  let mut checked : Nat := 0
  for (name, _) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    if prefixes.any (·.isPrefixOf name) then
      checked := checked + 1
      let axs ← collectAxioms name
      if axs.contains ``sorryAx then
        throwError "Ochevidnost axiom audit failed: {name} depends on sorryAx"
  logInfo m!"Ochevidnost axiom audit: {checked} declarations checked, zero sorryAx."
