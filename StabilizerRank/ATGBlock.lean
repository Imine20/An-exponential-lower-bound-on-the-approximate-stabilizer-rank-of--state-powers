module

public import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree

@[expose] public section

/-! The upstream wire obstruction, assembled from its component theorems.
There is no global instance of the hypotheses in this file. -/
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem noCrossing : NoCrossing := by
  let := HasNames.assemblyStep
  let := HasPanelCert.assemblyStep
  let := HasOpenLift.assemblyStep
  let := SparseGenus.assemblyStep
  let := HasSeparator.assemblyStep
  let := Graded.Numeric.assemblyStep
  let := HasMeso.assemblyStep
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    PatchImpliesCompression.assemblyStep CompressionImpliesPhaseA.assemblyStep Recut.assemblyStep

theorem blockObstruction : BlockObstruction :=
  @Tropical.assemblyStepBlock WireGeometry.PriceGeometry.assemblyStep
    WireGeometry.MetricResults.assemblyStep noCrossing

end StabilizerRank.ATG
