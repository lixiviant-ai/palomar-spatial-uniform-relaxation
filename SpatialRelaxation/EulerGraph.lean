module

public import SpatialRelaxation.EulerCylinder

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ}

abbrev CylJet (U : Set (Fin n → ℝ)) (T : ℝ) :=
  PiLp 2 (fun _ : Option (Fin n) => Lp ℝ 2 (cylMeasure U T))

def cylGraph (U : Set (Fin n → ℝ)) (T : ℝ) : Set (CylJet U T) :=
  {v | ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T),
    SobolevGradient (domainMeasure U) (fun x => v none (t,x))
      (fun x i => v (some i) (t,x))}

end SpatialRDAttractor.Entry
