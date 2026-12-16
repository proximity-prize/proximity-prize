import ProximityPrize.SubmissionLower.Jet88Price

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open K1_14 (Equation Jet FX atX)
open K1 (K I p node)
open scoped Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000

open K1_14_3 (SeedField)
open _root_.Research6966.NativeGraphExceptional (den rhs)
open NativeSurfaceCount (label)

def charge (d u : ℕ) := (262144^2 * (d+1)^2 * u + 179545^2 - 1) / 179545^2
def ordin (d u : ℕ) := charge d (3*u^2)
def slope (d r u : ℕ) := charge d ((6*r-1)*u)
theorem bound_charge (d u : ℕ) :
    (u:ℚ)*price (Fintype.card I) d 179545 ^ 2 ≤ charge d u := by
  rw [charge,←JointRouted.natCeil_div _ _ (by decide : 0<179545^2)]
  apply le_trans _ (Nat.le_ceil _)
  rw [price, show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
  push_cast
  exact le_of_eq (by ring)
theorem bound_total (d r u g v : ℕ) :
    (rate r u g v:ℚ)*price (Fintype.card I) d 179545 ^ 2 ≤
      ((ordin d u * g + slope d r u * v : ℕ) : ℚ) := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (bound_charge d (3*u^2)) (Nat.cast_nonneg g))
    (mul_le_mul_of_nonneg_right (bound_charge d ((6*r-1)*u)) (Nat.cast_nonneg v)))
  unfold rate
  push_cast
  exact le_of_eq (by ring)

theorem on_surface {u : P1.Words} {del : Finset I} {M:P1.ModelAt 34125 u del}
    {Γ T:Finset K} (F:P1.FamilyAt 179545 M Γ)
    {G:Pade.Row SeedField} (N:Research6966.PadeNativeQuotient.Native G)
    {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree) (wp:0<width)
    (bound:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179545) (tame:d<p)
    {H:Equation} (hn:H≠0)
    (laws:∀z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative =
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (roots:∀z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0) :
    T.card ≤ (2*G.graphDegree-1)*((p+1)*width) +
      (ordin d width*H.natDegree+slope d (G.graphDegree-1) width*K1_14_4.seedDegree H) := by
  have fit:179545≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have b := price_equation F sub hn N gp nonlinear wp bound ((K1_14_4.seedDegree_le_iff ..).mp le_rfl)
    char phys dp gap fit tame laws roots
  rw [← Nat.cast_le (α:=ℚ),Nat.cast_add]
  exact b.trans (add_le_add (le_refl _) (bound_total ..))
end Research6969.Jet88

