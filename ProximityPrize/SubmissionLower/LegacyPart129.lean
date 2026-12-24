-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart128

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem bound_result (j : Fin 2) (F G : Polynomial Form2) (m n B D : ℕ)
    (hf : ∀ i, degreeOf j (F.coeff i) ≤ B) (hg : ∀ i, degreeOf j (G.coeff i) ≤ D) :
    degreeOf j (F.resultant G m n) ≤ m * D + n * B := by
  let A := F.sylvester G m n
  have hl (i : Fin (m + n)) (l : Fin m) : degreeOf j (A i (l.castAdd n)) ≤ D := by
    simp only [A, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply hg
    · simp
  have hr (i : Fin (m + n)) (l : Fin n) : degreeOf j (A i (l.natAdd m)) ≤ B := by
    simp only [A, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply hf
    · simp
  change degreeOf j A.det ≤ _
  rw [Matrix.det_apply]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro π _
  have hp : degreeOf j (∏ i, A (π i) i) ≤ m * D + n * B := by
    apply (degreeOf_prod_le j Finset.univ _).trans
    rw [Fin.sum_univ_add]
    have h₁ : ∑ l : Fin m, degreeOf j (A (π (l.castAdd n)) (l.castAdd n)) ≤ ∑ _l : Fin m, D :=
      Finset.sum_le_sum fun l _ => hl _ l
    have h₂ : ∑ l : Fin n, degreeOf j (A (π (l.natAdd m)) (l.natAdd m)) ≤ ∑ _l : Fin n, B :=
      Finset.sum_le_sum fun l _ => hr _ l
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      using Nat.add_le_add h₁ h₂
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh | hh <;>
    simpa [hh, degreeOf_neg] using hp
theorem delta_cap (h : Marked u f s P Q R) :
    degreeOf 0 (deltaSeed P Q) ≤ 22737 ∧ degreeOf 1 (deltaSeed P Q) ≤ 22737 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := affine h
  have hw := Cut.small_width h
  unfold widthPair at hw
  constructor
  · refine (bound_result _ _ _ _ _ 0 1
      (fun i => (degreeOf_coeff_finSuccEquiv P 0 i).trans ha.le)
      (fun i => (degreeOf_coeff_finSuccEquiv Q 0 i).trans hc)).trans ?_
    rw [mul_zero,add_zero,mul_one,natDegree_finSuccEquiv]
    exact (le_max_left ..).trans hw
  · refine (bound_result _ _ _ _ _ 1 0
      (fun i => (degreeOf_coeff_finSuccEquiv P 1 i).trans hb)
      (fun i => (degreeOf_coeff_finSuccEquiv Q 1 i).trans hd.le)).trans ?_
    rw [mul_zero,zero_add,mul_one,natDegree_finSuccEquiv]
    exact (le_max_right ..).trans hw
theorem at_delta (hc : Clean P Q z) (hd : point z (deltaSeed P Q) ≠ 0) :
    IsCoprime (value z P) (value z Q) := by
  by_contra hn
  have hz := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hc.left.1,hn⟩
  rw [hc.left.2,hc.right.2,←natDegree_finSuccEquiv,←natDegree_finSuccEquiv,
    value_apply,value_apply,Polynomial.resultant_map_map] at hz
  exact hd hz
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
structure Clear (P Q : Form3) (z : K)  : Prop extends Clean P Q z where
  rel : IsCoprime (value z P) (value z Q)
theorem cycle_ne {L : Polynomial K} (h : Polynomial.eval (P1.node i) L ≠ 0) (n : ℕ) :
    Polynomial.eval (P1.node i) (cycleProd L n) ≠ 0 := by
  induction n with
  | zero => rw [cycleProd,Polynomial.eval_one];exact one_ne_zero
  | succ n ih =>
    rw [cycleProd,Polynomial.eval_mul]
    apply mul_ne_zero h
    change Polynomial.eval (P1.node i) ((cycleProd L n).map σ) ≠ 0
    rw [Soft.Twist.conjugate]
    exact pow_ne_zero _ ih
theorem Clear.nonvanishing (h : Clear P Q z) (i : I) :
    Polynomial.eval (P1.node i) (value z P) ≠ 0 ∧
    Polynomial.eval (P1.node i) (value z Q) ≠ 0 := by
  have he : Polynomial.eval (P1.node i) (cycleProd (value z P) 6) ≠ 0 := by
    by_contra hn
    have hp : Polynomial.eval (P1.node i) (value z P) = 0 := by
      by_contra hh
      exact cycle_ne hh 6 hn
    have hq : Polynomial.eval (P1.node i) (value z Q) = 0 := by
      by_contra hh
      rw [h.same] at hn
      exact cycle_ne (L := -value z Q) (by rw [Polynomial.eval_neg];exact neg_ne_zero.mpr hh) 6 hn
    obtain ⟨a,b,hb⟩ := h.rel
    have h₀ := congrArg (Polynomial.eval (P1.node i)) hb
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hp,hq,mul_zero,mul_zero,
      add_zero,Polynomial.eval_one] at h₀
    exact zero_ne_one h₀
  constructor
  · rw [cycleProd,Polynomial.eval_mul] at he
    exact left_ne_zero_of_mul he
  rw [h.same,cycleProd,Polynomial.eval_mul,Polynomial.eval_neg] at he
  exact neg_ne_zero.mp (left_ne_zero_of_mul he)
theorem clear (h : Marked u f s P Q R) :
    ∃ t ⊆ s, 117867350016967378 ≤ t.card ∧ ∀ z ∈ t, Clear P Q z := by
  obtain ⟨t,hs,ht,hc⟩ := clean h
  let D := t.filter (fun z => point z (deltaSeed P Q) = 0)
  obtain ⟨ha,hb⟩ := delta_cap h
  have he : encode (deltaSeed P Q) ≠ 0 :=
    fun hn => deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
  have hd : D.card ≤ 22737+p*22737 := by
    refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q) = 0
    rw [point_eq]
    exact (mem_filter.mp hz).2
  refine ⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
  · exact (show 117867350016967378 ≤ 117915795889157236 - (22737+p*22737)
      by decide +kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  exact ⟨hc z hm,at_delta (hc z hm) (fun he => hn (mem_filter.mpr ⟨hm,he⟩))⟩
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Matrix
theorem product_limits {ι : Type} [Fintype ι] {q : ι → JetRing} {A C : ι → ℕ}
    (h : ∀ i, Limits (A i) (C i) (C i) (q i)) :
    Limits (∑ i, A i) (∑ i, C i) (∑ i, C i) (∏ i, q i) :=
  ⟨WeightCap.prod fun i _ => (h i).label,WeightCap.prod fun i _ => (h i).jets,
    WeightCap.prod fun i _ => (h i).index⟩
theorem det_cost {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι JetRing)
    {A C : ι → ℕ} (h : ∀ i j, Limits (A j) (C j) (C j) (M i j)) :
    Limits (∑ i, A i) (∑ i, C i) (∑ i, C i) M.det := by
  rw [det_apply']
  refine Limits.sum fun π _ => ?_
  have hp := product_limits (fun i => h (π i) i)
  rw [← map_intCast (MvPolynomial.C (σ := Axis) (R := Generic))]
  exact hp.scal _
theorem detect {M : Type} [AddCommGroup M] [Module Generic M]
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : Module.Basis ι Generic M)
    (q : Matrix ι ι JetRing) (x : At) (L : M →ₗ[Generic] M)
    (he : ∀ i j, eval x (q i j) = v.repr (L (v j)) i) :
    eval x q.det ≠ 0 ↔ Function.Injective L := by
  have hd : (eval x).mapMatrix q = LinearMap.toMatrix v v L := by
    ext i j
    exact (he i j).trans (LinearMap.toMatrix_apply ..).symm
  rw [RingHom.map_det,hd]
  refine ⟨fun h => ?_,Orbit.matrix_ne _ _ _⟩
  have hi := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h))
  intro y z hy
  apply v.equivFun.injective
  apply hi
  rw [Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,
    LinearMap.toMatrix_mulVec_repr,hy]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
def Fits (f : Decoders) (A B : ℕ) (u : K → Generic) :=
  ∃ q : JetRing, Limits A B B q ∧ ∀ z : K, eval (atJet f z) q = u z
theorem combine {ι : Type} [Fintype ι] (L : (ι → Generic) →ₗ[Generic] Generic)
    {u : K → ι → Generic} (h : ∀ i, Fits f a b (fun z => u z i)) :
    Fits f a b (fun z => L (u z)) := by
  choose q hc he using h
  obtain ⟨c,hc'⟩ := row_repr L
  refine ⟨∑ i, C (c i) * q i,Limits.sum fun i _ => (hc i).scal _,fun z => ?_⟩
  dsimp only
  rw [map_sum,hc']
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,eval_C,he]
theorem minor {M ι R : Type} [AddCommGroup M] [Module Generic M]
    [Fintype R] [Fintype ι] [DecidableEq ι] (v : Module.Basis ι Generic M)
    (A B : ι → ℕ) (L : K → M →ₗ[Generic] (R → Generic))
    (h : ∀ j i, Fits f (A j) (B j) (fun z => L z (v j) i))
    (w : K) (hi : Function.Injective (L w)) :
    ∃ q : JetRing, Limits (∑ i, A i) (∑ i, B i) (∑ i, B i) q ∧
      eval (atJet f w) q ≠ 0 ∧ ∀ z : K, eval (atJet f z) q ≠ 0 → Function.Injective (L z) := by
  obtain ⟨g,hg⟩ := (L w).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ent (i j : ι) : Fits f (A j) (B j) (fun z => v.repr (g (L z (v j))) i) := by
    exact combine ((v.coord i).comp g) (u := fun z => L z (v j)) (h j)
  choose q hq hq' using ent
  let T : Matrix ι ι JetRing := Matrix.of q
  have ht (z : K) : eval (atJet f z) T.det ≠ 0 ↔ Function.Injective (g.comp (L z)) :=
    detect v T _ _ (fun i j => hq' i j z)
  refine ⟨T.det,det_cost T hq,(ht w).mpr ?_,fun z hz x y hxy => (ht z).mp hz (congrArg g hxy)⟩
  rw [hg]
  exact Function.injective_id
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Module
theorem column {M R : Type} [AddCommGroup M] [Module Generic M] [FiniteDimensional Generic M]
    [Fintype R] (L : K → (M × Generic) →ₗ[Generic] (R → Generic))
    (h : ∀ (x : M) i, Fits f 0 1 (fun z => L z (x,0) i))
    (hy : ∀ i, Fits f a b (fun z => L z (0,1) i))
    (w : K) (hi : Function.Injective (L w)) :
    ∃ q : JetRing, Limits a (b + finrank Generic M) (b + finrank Generic M) q ∧
      eval (atJet f w) q ≠ 0 ∧ ∀ z : K, eval (atJet f z) q ≠ 0 → Function.Injective (L z) := by
  let v := (finBasis Generic M).prod (Basis.singleton Unit Generic)
  let A : Fin (finrank Generic M) ⊕ Unit → ℕ := Sum.elim (fun _ => 0) (fun _ => a)
  let B : Fin (finrank Generic M) ⊕ Unit → ℕ := Sum.elim (fun _ => 1) (fun _ => b)
  have hx : ∀ j i, Fits f (A j) (B j) (fun z => L z (v j) i) := by
    rintro (j|⟨⟩) i
    · simpa [A,B,v,Basis.prod_apply] using h (finBasis Generic M j) i
    · simpa [A,B,v,Basis.prod_apply] using hy i
  have h₁ : ∑ i, A i = a := by simp [A,Fintype.sum_sum_type]
  have h₂ : ∑ i, B i = b + finrank Generic M := by simp [B,Fintype.sum_sum_type,add_comm]
  simpa only [h₁,h₂] using minor v A B L hx w hi
theorem Fits.constant (c : Generic) : Fits f a b (fun _ => c) :=
  ⟨C c,Limits.const _,fun _ => eval_C _⟩
theorem Fits.add {g h : K → Generic} (hg : Fits f a b g) (hh : Fits f a b h) :
    Fits f a b (fun z => g z + h z) := by
  obtain ⟨p,hp,he⟩ := hg
  obtain ⟨q,hq,he'⟩ := hh
  exact ⟨p+q,hp.add hq,fun z => by rw [map_add,he,he']⟩
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
theorem Fits.sum {ι : Type} {t : Finset ι} {g : ι → K → Generic}
    (h : ∀ i ∈ t, Fits f a b (g i)) : Fits f a b (fun z => ∑ i ∈ t, g i z) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Fits.constant (f:=f) (a:=a) (b:=b) 0)
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem Fits.mul {g h : K → Generic} (hg : Fits f a b g) (hh : Fits f d e h) :
    Fits f (a+d) (b+e) (fun z => g z * h z) := by
  obtain ⟨p,hp,he⟩ := hg
  obtain ⟨q,hq,he'⟩ := hh
  exact ⟨p*q,hp.mul hq,fun z => by rw [map_mul,he,he']⟩
theorem Fits.scale {g : K → Generic} (hg : Fits f a b g) (c : Generic) :
    Fits f a b (fun z => g z * c) := hg.mul (Fits.constant (a:=0) (b:=0) c)
theorem coefficient (hp : degreeOf 1 P + degreeOf 2 P ≤ n) (i : ℕ) :
    Fits f 0 n (fun z => ((value z P).map baseK).coeff i) := by
  let T := (layers P).coeff i
  simp only [Polynomial.coeff_map,value_apply]
  conv => rhs; ext z; rw [show (layers P).coeff i = T from rfl,T.as_sum,map_sum,map_sum]
  apply Fits.sum
  intro w hw
  have h₀ : w 0 ≤ degreeOf 1 P := (le_degreeOf_of_mem_support 0 hw).trans
    (degreeOf_coeff_finSuccEquiv P 0 i)
  have h₁ : w 1 ≤ degreeOf 2 P := (le_degreeOf_of_mem_support 1 hw).trans
    (degreeOf_coeff_finSuccEquiv P 1 i)
  have hx : Limits 0 1 1 (MvPolynomial.X (some 0) : JetRing) :=
    (Limits.jet_var _).mono le_rfl le_rfl (by decide)
  have hy : Limits 0 1 1 (MvPolynomial.X (some 1) : JetRing) := Limits.jet_var (d:=1) 1
  refine ⟨C (baseK (T.coeff w)) * (MvPolynomial.X (some 0)^w 0 * MvPolynomial.X (some 1)^w 1),
    (((hx.pow _).mul (hy.pow _)).mono (by simp) (by omega) (by omega)).scal _,?_⟩
  intro z
  dsimp only
  rw [point,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,atJet,jet,baseK,Soft.Twist.σ,frobenius_def]
theorem priced_mul (hp : degreeOf 1 P + degreeOf 2 P ≤ n) (i : ℕ) (F : Polynomial Generic) :
    Fits f 0 n (fun z => (((value z P).map baseK) * F).coeff i) := by
  simp only [Polynomial.coeff_mul]
  apply Fits.sum
  intro j _
  exact (coefficient hp _).scale _
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
abbrev center := toGeneric Polynomial.X
def pointAt (i : I) := baseK (P1.node i)
theorem vanish {F L : Polynomial Generic} (hd : F.natDegree ≤ 131071)
    (hl : 131071 < L.natDegree + m + J.card) (hn : L.eval center ≠ 0)
    (hs : ∀ i ∈ J, L.eval (pointAt i) ≠ 0) (h : L ∣ F)
    (ht : ∀ j : Fin m, Polynomial.eval center (Polynomial.hasseDeriv j.val F) = 0)
    (hx : ∀ i ∈ J, F.eval (pointAt i) = 0) : F = 0 := by
  have ha : (Polynomial.X - Polynomial.C center)^m ∣ F := by
    rw [← Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd, Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.taylor_coeff]
    exact ht ⟨j,hj⟩
  have hb : IsCoprime (Polynomial.X - Polynomial.C center) L :=
    (Polynomial.prime_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun h => hn (Polynomial.dvd_iff_isRoot.mp h))
  obtain ⟨G,rfl⟩ := h
  by_cases hg : G = 0
  · rw [hg,mul_zero]
  have hl' : L ≠ 0 := fun he => hn (by rw [he,Polynomial.eval_zero])
  rw [Polynomial.natDegree_mul hl' hg] at hd
  have hdiv := (hb.pow_left (m := m)).dvd_of_dvd_mul_left ha
  rw [←Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd,Polynomial.X_pow_dvd_iff] at hdiv
  let x : ↥J → Generic := fun i => pointAt i.val
  have hi : Function.Injective x := fun _ _ hh => Subtype.ext (P1.node.injective (baseK.injective hh))
  have hh (i : ↥J) : x i ≠ center := fun he =>
    Polynomial.X_ne_C (P1.node i.val) (injGeneric he.symm)
  refine (hg (mixed_zero hi hh (by rw [Fintype.card_coe];omega :
    G.natDegree < m + Fintype.card ↥J) le_rfl ?_ ?_)).elim
  · intro j
    rw [← Polynomial.taylor_coeff]; exact hdiv _ j.isLt
  intro i
  have he := hx i.val i.property
  rw [Polynomial.eval_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (hs _ i.property)
def width (J : Finset I) := max (109971-J.card) 1
theorem independent (hc : Orbit.Clear P Q z) (he : 21101 ≤ degreeOf 0 Q)
    {F G : Polynomial Generic} (hd : F.natDegree ≤ 131071)
    (h : (value z P).map baseK * F + (value z Q).map baseK * G = 0)
    (ht : ∀ j : Fin (width J), Polynomial.eval center (Polynomial.hasseDeriv j.val F) = 0)
    (hx : ∀ i ∈ J, F.eval (pointAt i) = 0) : F = 0 ∧ G = 0 := by
  have hr : IsCoprime ((value z P).map baseK) ((value z Q).map baseK) :=
    hc.rel.map (Polynomial.mapRingHom baseK)
  have hdv : (value z Q).map baseK ∣ F :=
    hr.symm.dvd_of_dvd_mul_left ((eq_neg_of_add_eq_zero_left h).symm ▸
      dvd_neg.mpr (dvd_mul_right _ _))
  have hn : Polynomial.eval center ((value z Q).map baseK) ≠ 0 := by
    rw [center,baseK,centre_eval]
    exact (map_ne_zero_iff toGeneric injGeneric).mpr hc.right.1
  have hs (i : I) (_ : i ∈ J) : Polynomial.eval (pointAt i) ((value z Q).map baseK) ≠ 0 := by
    rw [pointAt,Polynomial.eval_map_apply]
    exact (map_ne_zero_iff _ baseK.injective).mpr (hc.nonvanishing i).2
  have hf := vanish hd (by rw [Polynomial.natDegree_map,hc.right.2];unfold width;omega) hn hs hdv ht hx
  rw [hf,mul_zero,zero_add] at h
  exact ⟨hf,(mul_eq_zero.mp h).resolve_left (fun hz => hn (by rw [hz,Polynomial.eval_zero]))⟩
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
abbrev Vector := Polynomial.degreeLT Generic 131072
abbrev Unknown := Vector × Vector
abbrev Keys (J : Finset I) (m : ℕ) := Fin 153809 ⊕ Fin m ⊕ ↥J
abbrev Assign (J : Finset I) (m : ℕ) := Keys J m → Generic
theorem dimension : Module.finrank Generic Unknown = 262144 := by
  rw [Module.finrank_prod, (Polynomial.degreeLTEquiv Generic 131072).finrank_eq,
    Module.finrank_pi,Fintype.card_fin]
theorem vector_degree (F : Vector) : F.val.natDegree ≤ 131071 := by
  by_cases hn : F.val = 0
  · simp [hn]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    (Polynomial.mem_degreeLT.mp F.property))
def asVector (F : Polynomial K) (hd : F.natDegree ≤ 131071) : Vector :=
  ⟨F.map baseK,Polynomial.mem_degreeLT.mpr (by
    apply lt_of_le_of_lt Polynomial.degree_map_le
    by_cases hn : F = 0
    · rw [hn,Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hd))⟩
def relation (P Q : Form3) (z : K) : Unknown →ₗ[Generic] Polynomial Generic :=
  ((LinearMap.mulLeft Generic ((value z P).map baseK)).comp (Polynomial.degreeLT Generic 131072).subtype).coprod
    ((LinearMap.mulLeft Generic ((value z Q).map baseK)).comp (Polynomial.degreeLT Generic 131072).subtype)
theorem relation_apply (F : Unknown) :
    relation P Q z F = (value z P).map baseK * F.1.val + (value z Q).map baseK * F.2.val := rfl
def observe (P Q : Form3) (J : Finset I) (m : ℕ) (z : K) :
    Unknown →ₗ[Generic] Assign J m :=
  let π := (Polynomial.degreeLT Generic 131072).subtype.comp (LinearMap.fst Generic Vector Vector)
  LinearMap.pi (fun i => Sum.elim
    (fun j : Fin 153809 => (Polynomial.lcoeff Generic j.val).comp (relation P Q z))
    (Sum.elim
      (fun j : Fin m => ((Polynomial.leval center).comp (Polynomial.hasseDeriv j.val)).comp π)
      (fun j : ↥J => (Polynomial.leval (pointAt j.val)).comp π)) i)
theorem observe_cost (h : Marked u f s P Q R) (F : Unknown) (i : Keys J m) :
    Fits f 0 1 (fun z => observe P Q J m z F i) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := Orbit.affine h
  rcases i with i | i | i
  · exact (priced_mul (by omega : degreeOf 1 P + degreeOf 2 P ≤ 1) i.val F.1.val).add
      (priced_mul (by omega : degreeOf 1 Q + degreeOf 2 Q ≤ 1) i.val F.2.val)
  · exact Fits.constant (Polynomial.eval center (Polynomial.hasseDeriv i.val F.1.val))
  · exact Fits.constant (F.1.val.eval (pointAt i.val))
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
theorem relation_degree (h : Marked u f s P Q R) (F : Unknown) :
    (relation P Q z F).natDegree ≤ 153808 := by
  have he := Cut.small_width h
  unfold widthPair at he
  have hp := (value_degree z P).trans ((le_max_left ..).trans he)
  have hq := (value_degree z Q).trans ((le_max_right ..).trans he)
  rw [relation_apply]
  refine (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_mul_le.trans ?_)
    (Polynomial.natDegree_mul_le.trans ?_)) <;> rw [Polynomial.natDegree_map] <;>
    have := vector_degree F.1 <;> have := vector_degree F.2 <;> omega
theorem observe_inj (h : Marked u f s P Q R) (hc : Orbit.Clear P Q z)
    (he : 21101 ≤ degreeOf 0 Q) :
    Function.Injective (observe P Q J (width J) z) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  have h₀ : relation P Q z F = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    change (relation P Q z F).coeff n = (0 : Polynomial Generic).coeff n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 153809
    · exact congrFun hF (.inl ⟨n,hn⟩)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((relation_degree h F).trans_lt (by omega))
  rw [relation_apply] at h₀
  obtain ⟨ha,hb⟩ := independent (J := J) hc he (vector_degree F.1) h₀
    (fun j => congrFun hF (.inr (.inl j))) (fun i hi => congrFun hF (.inr (.inr ⟨i,hi⟩)))
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
def actual (h : Marked u f s P Q R) (hz : z ∈ s) : Unknown :=
  ⟨asVector (f z) (Soft.poly_bound h.family z hz),
    asVector (Soft.Twist.primeMap f z) (Polynomial.natDegree_map_le.trans
      (Soft.poly_bound h.family z hz))⟩
theorem actual_row (h : Marked u f s P Q R) (hz : z ∈ s) :
    relation P Q z (actual h hz) = (value z R).map baseK := by
  rw [← h.law z hz,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  rfl
theorem actual_jet (h : Marked u f s P Q R) (hz : z ∈ s) (j : ℕ) :
    Polynomial.eval center (Polynomial.hasseDeriv j (actual h hz).1.val) =
      toGeneric (Polynomial.hasseDeriv j (f z)) := by
  change Polynomial.eval center (Polynomial.hasseDeriv j ((f z).map baseK)) = _
  rw [Polynomial.hasseDeriv_map,center,baseK,centre_eval]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {U ι : Type} [AddCommGroup U] [Module Generic U]
def adjoin (T : U →ₗ[Generic] (ι → Generic)) (b : ι → Generic)
    (g : U →ₗ[Generic] Generic) (c : Generic) :
    U × Generic →ₗ[Generic] (Option ι → Generic) :=
  let A := T.coprod ((LinearMap.id (R:=Generic) (M:=Generic)).smulRight b)
  let C' := g.coprod ((LinearMap.id (R:=Generic) (M:=Generic)).smulRight c)
  LinearMap.pi fun i => Option.elim i C' (fun j => (LinearMap.proj j).comp A)
theorem adjoin_spec {T : U →ₗ[Generic] (ι → Generic)} {b : ι → Generic}
    {g : U →ₗ[Generic] Generic} {c : Generic} {v : U} (ht : Function.Injective T)
    (hb : T v = b) :
    Function.Injective (adjoin T b g c) ↔ g v ≠ c := by
  subst b
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro hn he
    have hz : adjoin T (T v) g c (-v,1) = 0 := by
      funext i
      cases i <;> simp [adjoin,he]
    exact one_ne_zero (congrArg Prod.snd (hn _ hz))
  rintro h ⟨x,y⟩ hx
  have hh : T (x + y • v) = T 0 := by
    rw [map_add,map_smul,map_zero]
    exact funext (fun j => congrFun hx (some j))
  have hg : g x + y * c = 0 := congrFun hx none
  have he : g x + y * g v = 0 := by
    rw [← smul_eq_mul,← map_smul,← map_add,ht hh,map_zero]
  have hz : y = 0 := (mul_eq_zero.mp (show y * (g v - c) = 0 by
    rw [mul_sub];linear_combination he - hg)).resolve_right (sub_ne_zero.mpr h)
  subst y
  simpa using (show (x, (0:Generic)) = (0,0) from Prod.ext (by simpa using ht hh) rfl)
theorem criterion [Fintype ι] [FiniteDimensional Generic U]
    (T : K → U →ₗ[Generic] (ι → Generic)) (B : K → ι → Generic)
    (g : U →ₗ[Generic] Generic) (C' : K → Generic)
    (hc : ∀ v i, Fits f 0 1 (fun z => T z v i))
    (hb : ∀ i, Fits f a b (fun z => B z i)) (hd : Fits f a b C')
    {w : K} (hi : Function.Injective (adjoin (T w) (B w) g (C' w))) :
    ∃ q : JetRing, Limits a (b + Module.finrank Generic U) (b + Module.finrank Generic U) q ∧
      eval (atJet f w) q ≠ 0 ∧
        ∀ z, eval (atJet f z) q ≠ 0 → Function.Injective (adjoin (T z) (B z) g (C' z)) := by
  refine column (fun z => adjoin (T z) (B z) g (C' z)) ?_ ?_ w hi
  · rintro v (_|i)
    · simpa [adjoin] using (Fits.constant (f:=f) (a:=0) (b:=1) (g v))
    · simpa [adjoin] using hc v i
  · rintro (_|i)
    · simpa [adjoin] using hd
    · simpa [adjoin] using hb i
end Recover
end Koala73.Slices.PairSeed
end
end
