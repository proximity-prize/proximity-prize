import ProximityPrize.SubmissionLower.JetInfinity
set_option linter.all false
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JetInfinity
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {d n : ℕ} {F G : Form k} {x y : Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Z" => (Polynomial.X : Polynomial k)

theorem turn_var {w : Coord → ℕ} (hw : Monotone w) (i : Coord) :
    WeightCap w (w i) (turn d (xx i)) := by
  have v (i j : Coord) (h : j ≤ i) : WeightCap w (w i) (xx j) :=
    (WeightCap.var _).mono (hw h)
  have c (i j : Coord) (h : j ≤ i) (a : Polynomial k) :
      WeightCap w (w i) (cc a * xx j) := (v i j h).scal _
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · simpa only [turn,aeval_X,flipVec,Matrix.cons_val] using (v 0 0 le_rfl)
  · have h := (c 1 0 (by decide) d).sub (v 1 1 le_rfl)
    simpa only [turn,aeval_X,flipVec,Matrix.cons_val,map_natCast] using h
  · have h := ((c 2 0 (by decide) ((d:Polynomial k)*((d:Polynomial k)-1))).sub
      (c 2 1 (by decide) (2*((d:Polynomial k)-1)))).add (v 2 2 le_rfl)
    simpa only [turn,aeval_X,flipVec,Matrix.cons_val,map_natCast,map_mul,map_sub,
      map_one,map_ofNat] using h
  · have h := (((c 3 0 (by decide) ((d:Polynomial k)*((d:Polynomial k)-1)*((d:Polynomial k)-2))).sub
      (c 3 1 (by decide) (3*((d:Polynomial k)-1)*((d:Polynomial k)-2)))).add
      (c 3 2 (by decide) (3*((d:Polynomial k)-2)))).sub (v 3 3 le_rfl)
    simpa only [turn,aeval_X,flipVec,Matrix.cons_val,map_natCast,map_mul,map_sub,
      map_one,map_ofNat] using h

theorem turn_bound {w : Coord → ℕ} (hw : Monotone w) (x : Shape) (p : Polynomial k) :
    WeightCap w (Finsupp.weight w x) (turn d (monomial x p)) := by
  have hc : WeightCap w 0 (turn d (cc p)) := by
    rw [turn,aeval_C,algebraMap_eq]
    exact WeightCap.const _
  exact (WeightCap.term (turn d).toRingHom (a:=x) (c:=p)
    hc (turn_var hw)).mono (by simp)

theorem twist_bound (x : Shape) (p : Polynomial k)
    (hy : y ∈ (twist d (monomial x p)).support) {w : Coord → ℕ} (hw : Monotone w) :
    Finsupp.weight w y ≤ Finsupp.weight w x := by
  rw [twisted,MvPolynomial.mem_support_iff,scale_coeff] at hy
  exact turn_bound (d:=d) hw x p y (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hy))

theorem turn_coeff (x y : Shape) (p : Polynomial k) :
    ((turn d (monomial x p)).coeff y).natDegree ≤ p.natDegree := by
  let v := flipVec (d:MvPolynomial Coord k) (MvPolynomial.X (σ:=Coord) (R:=k))
  let Q := (v 0)^(x 0)*(v 1)^(x 1)*(v 2)^(x 2)*(v 3)^(x 3)
  have eq : turn d (monomial x p) = cc p * MvPolynomial.map Polynomial.C Q := by
    rw [mono_eq]
    simp only [turn,aeval_C,algebraMap_eq,aeval_X,Q,v,flipVec,Matrix.cons_val,
      map_natCast,map_add,map_sub,map_mul,map_pow,map_X,map_one,map_ofNat,mul_assoc]
  rw [eq,coeff_C_mul,coeff_map]
  exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,add_zero])

theorem twist_coeff (x y : Shape) (p : Polynomial k) :
    ((twist d (monomial x p)).coeff y).natDegree ≤ p.natDegree + ord y := by
  rw [twisted,scale_coeff]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (turn_coeff _ _ _)
    (by rw [Polynomial.natDegree_X_pow]))

def lower (k : Type) [Field k] (S : Finset Shape) := seriesSpace k S ord
def upper (k : Type) [Field k] (S : Finset Shape) (d n : ℕ) :=
  seriesSpace k S (fun x => n+ord x-d*x.degree)
def frame (k : Type) [Field k] (S : Finset Shape) (d n : ℕ) :=
  lower k S ⊔ (upper k S d n).map (twist d)

instance finite_frame (S : Finset Shape) :
    Module.Finite k (frame k S d n) := by
  unfold frame lower upper
  infer_instance

theorem frame_dim (k : Type) [Field k] (S : Finset Shape) (d n : ℕ) :
    (∑ x ∈ S,(n+2*ord x-d*x.degree)) ≤ finrank k (frame k S d n) := by
  unfold frame lower upper
  have hinj : Function.Injective ((twist (k:=k) d).domRestrict
      (seriesSpace k S (fun x => n+ord x-d*x.degree))) := by
    intro F G he
    exact Subtype.ext (twist_injective d he)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (seriesSpace k S ord)
    ((seriesSpace k S (fun x => n+ord x-d*x.degree)).map (twist d))
  rw [disjoint_low,finrank_bot,add_zero,←LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hinj,
      series_dim,series_dim] at h
  rw [←LinearMap.range_domRestrict,h,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem pieces {S : Finset Shape} (hf : F ∈ frame k S d n) :
    ∃ L U : Form k, L ∈ seriesSpace k S ord ∧
      U ∈ seriesSpace k S (fun x => n+ord x-d*x.degree) ∧ L+twist d U = F := by
  obtain ⟨L,hL,_,⟨U,hU,rfl⟩,he⟩ := Submodule.mem_sup.mp hf
  exact ⟨L,U,hL,hU,he⟩

end Aster71.Contact.JetInfinity
end
