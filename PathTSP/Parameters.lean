import PathTSP.Polynomial
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


theorem poly_detBits : Poly₂ detBits :=
  fun a b => (Poly.mul (Poly.add a b) a)

theorem poly_startBits : Poly startBits :=
  ((fun a : Poly (fun i => i) => (Poly.mul (Poly.add a (Poly.num 2)) a)) Poly.id)

theorem poly_budget : Poly₂ Ell.budget :=
  fun a b => (Poly.mul (Poly.mul (Poly.num 128) a) (Poly.add (Poly.add (poly_detBits a (Poly.mul (Poly.num 2) b)) (poly_startBits.comp a)) (Poly.num 1)))

theorem poly_height : Poly₃ height :=
  fun a b c => (Poly.add (Poly.add (Poly.add a (Poly.num 2)) c) (Poly.add a (Poly.mul b (Poly.num 2))))

theorem poly_rowBits : Poly₂ rowBits :=
  fun a b => (Poly.mul (Poly.add b (Poly.num 2)) (Poly.add a (Poly.num 1)))

theorem poly_matrixBits : Poly₂ matrixBits :=
  fun a b => (Poly.add (poly_rowBits a b) (Poly.add b b))

theorem poly_vertexBits : Poly₂ vertexBits :=
  fun a b => (poly_detBits a (poly_matrixBits a b))

theorem poly_precision : Poly₂ precision :=
  fun a b => (Poly.add (poly_vertexBits (Poly.add a (Poly.num 1)) b) (Poly.num 1))

theorem poly_tolerance : Poly₂ tolerance :=
  fun a b => (Poly.add (Poly.add (poly_precision a b) (Poly.num 1)) (Poly.add a b))

theorem poly_padding : Poly₂ padding :=
  fun a b => (Poly.add (poly_tolerance a b) b)

theorem poly_iterations : Poly₂ iterations :=
  fun a b => (Poly.add (poly_budget a (poly_padding a b)) (Poly.num 1))

theorem poly_precisionBits : Poly precisionBits :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add a a) (Poly.num 1))) Poly.id)

theorem poly_stages : Poly₂ stages :=
  fun a b => (Poly.add a (poly_precisionBits.comp b))

theorem poly_digits : Poly₂ digits :=
  fun a b => (Poly.add (Poly.add a b) (Poly.num 2))

theorem poly_extra : Poly₃ extra :=
  fun a b c => (Poly.add (poly_stages (poly_digits a c) b) (Poly.num 2))

theorem poly_queryBits : Poly₂ queryBits :=
  fun a b => (Poly.add b (poly_extra a (poly_vertexBits a b) b))

theorem poly_clearBits : Poly₂ clearBits :=
  fun a b => (Poly.add (Poly.mul (Poly.mul a (Poly.add a (Poly.num 1))) b) b)

theorem poly_solutionBits : Poly₂ solutionBits :=
  fun a b => (poly_detBits a (poly_clearBits a b))

theorem poly_initSize : Poly₂ initSize :=
  fun a b => (Poly.add (Poly.add a (Poly.num 2)) b)

theorem poly_invSize : Poly invSize :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.num 6) a)) Poly.id)

theorem poly_shrinkSize : Poly shrinkSize :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add (Poly.num 3) (Poly.add (poly_invSize.comp a) (poly_invSize.comp a))) (Poly.num 1))) Poly.id)

theorem poly_scaleSize : Poly₂ scaleSize :=
  fun a b => (Poly.mul (Poly.num 3) (poly_height a b (poly_iterations a b)))

theorem poly_addSize : Poly₂ addSize :=
  fun a b => (Poly.add (Poly.add (Poly.add (Poly.add (poly_shrinkSize.comp a) (Poly.add (Poly.add (poly_invSize.comp a) (Poly.add (poly_scaleSize a b) (poly_scaleSize a b))) (Poly.add b b))) (Poly.num 1)) (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (poly_invSize.comp a) (Poly.add (Poly.add b (poly_tolerance a b)) (Poly.num 1))) (Poly.add (poly_scaleSize a b) (poly_scaleSize a b))) (Poly.add (poly_invSize.comp a) (poly_scaleSize a b))) (Poly.num 1)) b)) (Poly.num 1))

theorem poly_atSize : Poly₃ atSize :=
  fun a b c => (Poly.add (poly_initSize a b) (Poly.mul c (poly_addSize a b)))

theorem poly_engineBits : Poly₂ engineBits :=
  fun a b => (poly_atSize a b (poly_iterations a b))

theorem poly_querySize : Poly₂ querySize :=
  fun a b => (poly_solutionBits a (poly_engineBits a b))

theorem poly_reconBits : Poly₂ reconBits :=
  fun a b => (Poly.add (Poly.add (poly_stages a b) (Poly.num 1)) (poly_precisionBits.comp b))

theorem poly_encBits : Poly₂ encBits :=
  fun a b => (Poly.add (Poly.mul a b) b)

end PathTSP.LP
