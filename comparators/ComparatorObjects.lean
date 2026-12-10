import JointMoments.Limit

open JointMoments MeasureTheory
noncomputable section

/-! Verifier-side expressions for the finite Painlevé input and equation (27).
These definitions specify the Fourier weight and differential operators.
They carry no assertion that the finite Painlevé equation holds. -/
namespace JointMomentsComparator.Objects

def cauchyFourierMoment (N : ℕ) (s u : ℝ) (m : ℕ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ m * (CauchyMoments.cauchyWeight (s + (N : ℝ)) x : ℂ) *
    Complex.exp (Complex.I * ((u * x / 2 : ℝ) : ℂ))

def finiteCauchyHankel (N : ℕ) (s u : ℝ) : ℂ :=
  Matrix.det (fun i j : Fin N => cauchyFourierMoment N s u (i.val + j.val))

def hankelXi (N : ℕ) (s : ℝ) (u : ℝ) : ℝ :=
  u * deriv (fun v => Real.log (finiteCauchyHankel N s v).re) u

def centeredV (s N : ℝ) (G : ℝ → ℝ) (u : ℝ) : Prop :=
  (u * deriv (deriv G) u) ^ 2 =
    -4 * u * (deriv G u) ^ 3 + (4 * s ^ 2 + u ^ 2 + 4 * G u) * (deriv G u) ^ 2 +
      u * (N ^ 2 + 2 * N * s - 2 * G u) * deriv G u + (G u - N * (N + 2 * s)) * G u

def normalizedTraceCharacteristic (N : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  ∫ x : Row N, Complex.exp (Complex.I * ((t * normalizedTrace x / 2 : ℝ) : ℂ))
    ∂huaPickrell N s

def finiteXi (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (normalizedTraceCharacteristic N s u).re) t

end JointMomentsComparator.Objects
