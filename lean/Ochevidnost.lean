import Ochevidnost.AxiomAudit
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

/-! Every declaration of every module of this package, private and auxiliary ones included, may
depend on `propext`, `Classical.choice` and `Quot.sound` only. -/

open Lean Elab Command Ochevidnost in
#eval show CommandElabM Unit from do
  let roots := AxiomAudit.declarations (← getEnv) (`Ochevidnost).isPrefixOf
  AxiomAudit.check roots
  logInfo m!"Ochevidnost axiom audit: {roots.size} declarations checked; no axiom besides propext, Classical.choice and Quot.sound."
