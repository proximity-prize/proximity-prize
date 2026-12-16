import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCapture47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
structure Graph (K : Type) [Field K] (q d : ℕ) where
  A : K[X]
  B : K[X]
  S : Finset K
  hq : q=1 ∨ q=2
  hd : 0< d
  ad : A.natDegree≤ d
  bd : B.natDegree≤ d
  da : A.derivative=0
  db : B.derivative=0
  rd : ∀z∈S,(A+C (z^q)*B).natDegree=d
  pr : ∀z∈S,IsCoprime (A+C (z^q)*B) B
  cp : ∀z∈S,∀y∈S,z≠y → IsCoprime (A+C (z^q)*B) (A+C (y^q)*B)

namespace Graph
variable {q d : ℕ} (g : Graph K q d)
def r (z:K) := g.A+C (z^q)*g.B

theorem dr (z:K) : (g.r z).derivative=0 := by
  rw [r,derivative_add,derivative_C_mul,g.da,g.db,mul_zero,add_zero]

theorem nz (z:K) (hz:z∈g.S) : g.r z≠0 := by
  have hh : 0<(g.r z).natDegree := (g.rd z hz).symm ▸ g.hd
  exact fun e => by simp [e] at hh

theorem poly_zero (P:K[X]) (pd:P.natDegree< g.S.card*d)
    (div:∀z∈g.S,g.r z∣P) : P=0 := by
  by_contra pn
  have dvd : (∏z∈g.S,g.r z)∣P := by
    apply Finset.prod_dvd_of_coprime _ div
    exact fun z hz y hy e => g.cp z hz y hy e
  have cap := natDegree_le_of_dvd dvd pn
  rw [natDegree_prod _ _ g.nz] at cap
  have size := (Finset.sum_le_sum (s:=g.S)
    (f:=fun _ => d) (g:=fun z => (g.r z).natDegree) (fun z hz => (g.rd z hz).symm.le)).trans cap
  simp only [Finset.sum_const,nsmul_eq_mul] at size
  exact pd.not_ge size

theorem linear_zero (P Q:K[X]) {e:ℕ} (size:d+2*e< g.S.card*d)
    (pd:P.natDegree≤ e) (qd:Q.natDegree≤ e) (q1:q=1 → Q=0)
    (div:∀z∈g.S,g.r z∣P+C z*Q) : P=0 ∧ Q=0 := by
  have red (qq:Q=0) : P=0 ∧ Q=0 := by
    refine ⟨g.poly_zero _ (by omega) ?_,qq⟩
    exact fun z hz => by simpa [qq] using div z hz
  rcases g.hq with h|h
  · exact red (q1 h)
  let W := g.B*P^2+g.A*Q^2
  have ident (z:K) : W - g.r z*Q^2 = g.B*(P+C z*Q)^2 := by
    unfold W r
    rw [show z^q=z^2 by rw [h],map_pow,add_pow_char _ _ 2,mul_pow]
    linear_combination -(g.B * (C z)^2*Q^2) * (CharTwo.two_eq_zero (R:=K[X]))
  have hy : W=0 := by
    apply g.poly_zero
    · apply lt_of_le_of_lt _ size
      unfold W
      refine natDegree_add_le_of_degree_le ?_ ?_
      · apply natDegree_mul_le.trans
        rw [natDegree_pow]
        have := g.bd
        omega
      · apply natDegree_mul_le.trans
        rw [natDegree_pow]
        have := g.ad
        omega
    intro z hz
    rw [←sub_add_cancel W (g.r z*Q^2),ident]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (div z hz) (by decide : 2≠0)) _) (dvd_mul_right _ _)
  have V : Q^2=0 := by
    apply g.poly_zero
    · rw [natDegree_pow]
      omega
    intro z hz
    have H := ident z
    rw [hy,zero_sub,CharTwo.neg_eq] at H
    have dv : g.r z ^ 2 ∣ g.r z *Q^2 := by
      rw [H]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div z hz) 2) _
    rw [sq] at dv
    exact (mul_dvd_mul_iff_left (g.nz z hz)).mp dv
  exact red (eq_zero_of_pow_eq_zero V)
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
