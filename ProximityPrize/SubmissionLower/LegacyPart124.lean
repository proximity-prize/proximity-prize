-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart123

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem at_least_one (hr : IsRelPrime P Q) (x : K) : look x P ≠ 0 ∨ look x Q ≠ 0 := by
  by_contra! hn
  let L := Polynomial.X - Polynomial.C (C x : Form2)
  have f (R : Form3) (he : look x R = 0) : layers.symm L ∣ R := by
    have h : L ∣ layers R := Polynomial.dvd_iff_isRoot.mpr he
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd layers.symm h
  have ha := (hr (f P hn.1) (f Q hn.2)).map layers
  rw [AlgEquiv.apply_symm_apply] at ha
  exact Polynomial.not_isUnit_X_sub_C _ ha
theorem divide {a b c : Form3} (hr : IsRelPrime P Q) (hp : P ≠ 0) (hc : c ≠ 0)
    (he : a * (c*Q) = b * (c*P)) : ∃ r, a = r*P ∧ b = r*Q := by
  rw [←mul_assoc,mul_right_comm,←mul_assoc b,mul_right_comm b] at he
  have hv := mul_right_cancel₀ hc he
  have hd : P ∣ a := hr.dvd_of_dvd_mul_right (show P ∣ a * Q from ⟨b,by rw [hv,mul_comm]⟩)
  obtain ⟨r,rfl⟩ := hd
  refine ⟨r,mul_comm ..,mul_right_cancel₀ hp ?_⟩
  rw [←hv];ring
theorem transfer (i : I) (a b r m : Form3)
    (ha : T.A = a*m) (hb : T.B = b*m) (hc : T.R = r*m) (hn : look (P1.node i) m ≠ 0) :
    look (P1.node i) a * feed u i + look (P1.node i) b * feed' u i = look (P1.node i) r := by
  have h := T.eqns i
  rw [ha,hb,hc,map_mul,map_mul,map_mul] at h
  apply mul_right_cancel₀ hn
  rw [add_mul,mul_right_comm _ _ (look _ m),mul_right_comm (look _ b) _ (look _ m)]
  exact h
def Dominates (T W : Line u) :=
  (∀ i, degreeOf i T.A ≤ degreeOf i W.A) ∧
  (∀ i, degreeOf i T.B ≤ degreeOf i W.B) ∧
  (∀ i, degreeOf i T.R ≤ degreeOf i W.R)
theorem deg_le {m a b : Form3} (hm : m ≠ 0) (h : b = a*m) (i : Fin 3) :
    degreeOf i a ≤ degreeOf i b := by
  rw [h]
  by_cases ha : a = 0
  · simp [ha]
  rw [degreeOf_mul_eq ha hm];omega
theorem meet (ht : Allowed T) (hw : Allowed W) (h : Critical u f s) :
    ∃ U : Line u, Dominates U T ∧ Dominates U W := by
  obtain ⟨m,n,b,hr,hb,hb'⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors T.B (ht.live h) W.B
  have hn := hw.live h
  have hm := ht.live h
  rw [←hb] at hm
  rw [←hb'] at hn
  have h₁ := right_ne_zero_of_mul hm
  have h₂ := right_ne_zero_of_mul hn
  have h₀ := left_ne_zero_of_mul hm
  obtain ⟨ea,ec⟩ := ht.parallel hw h
  rw [←hb,←hb'] at ea ec
  obtain ⟨a,ha,ha'⟩ := divide hr h₁ h₀ ea
  obtain ⟨r,hc,hc'⟩ := divide hr h₁ h₀ ec
  have ht (i : I) : look (P1.node i) a * feed u i + look (P1.node i) b * feed' u i =
      look (P1.node i) r := by
    rcases at_least_one hr (P1.node i) with hy|hy
    · exact transfer i a b r m ha hb.symm hc hy
    exact transfer i a b r n ha' hb'.symm hc' hy
  exact ⟨⟨a,b,r,.inr (.inl h₀),ht⟩,⟨deg_le h₁ ha,deg_le h₁ hb.symm,deg_le h₁ hc⟩,
    ⟨deg_le h₂ ha',deg_le h₂ hb'.symm,deg_le h₂ hc'⟩⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
variable {d' t' a' b' : ℕ}
theorem Dominates.inherit (h : Dominates S T) (hb : Bounds T d t a b) :
    Bounds S d t a b :=
  ⟨fun i => (h.1 i).trans (hb.1 i),fun i => (h.2.1 i).trans (hb.2.1 i),
    fun i => (h.2.2 i).trans (hb.2.2 i)⟩
theorem Bounds.minimize (ht : Bounds T d t a b) (ht' : Bounds T d' t' a' b') :
    Bounds T (min d d') (min t t') (min a a') (min b b') := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have h₀ := ht.1 i
    have h₁ := ht'.1 i
    fin_cases i <;> simp [bd3] at h₀ h₁ ⊢ <;> omega
  · have h₀ := ht.2.1 i
    have h₁ := ht'.2.1 i
    fin_cases i <;> simp [bd3] at h₀ h₁ ⊢ <;> omega
  have h₀ := ht.2.2 i
  have h₁ := ht'.2.2 i
  fin_cases i <;> simp [bd3] at h₀ h₁ ⊢ <;> omega
theorem fuse (h : Critical u f s) (ht : Bounds T d t a b) (hw : Bounds W d' t' a' b')
    (ht' : Allowed T) (hw' : Allowed W) :
    ∃ U : Line u, Bounds U (min d d') (min t t') (min a a') (min b b') := by
  obtain ⟨U,h₁,h₂⟩ := meet ht' hw' h
  exact ⟨U,(h₁.inherit ht).minimize (h₂.inherit hw)⟩
theorem join (h : Critical u f s) : ∃ L : Line u, Bounds L 40121 40121 7 7 := by
  obtain ⟨⟨P,hp⟩,⟨Q,hq⟩,⟨R,hr⟩,⟨S,hs⟩⟩ := four u
  obtain ⟨U,hu⟩ := fuse h hp hq (hp.allow (by decide) (by decide) (by decide) (by decide))
    (hq.allow (by decide) (by decide) (by decide) (by decide))
  obtain ⟨V,hv⟩ := fuse h hr hs (hr.allow (by decide) (by decide) (by decide) (by decide))
    (hs.allow (by decide) (by decide) (by decide) (by decide))
  exact fuse h hu hv (hu.allow (by decide) (by decide) (by decide) (by decide))
    (hv.allow (by decide) (by decide) (by decide) (by decide))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
open Soft.Twist (missed)
theorem Allowed.error (ht : Allowed T) (h : Family u f s) (z : K) (hz : z ∈ s) (i : I) :
    Polynomial.eval (P1.node i) (value z T.A) * err u f z i +
    Polynomial.eval (P1.node i) (value z T.B) * (err u f z i)^p = 0 := by
  have h₁ := congrArg (Polynomial.eval (P1.node i)) (ht.compare h z hz)
  unfold primeMap at h₁
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Soft.Twist.conjugate] at h₁
  have h₂ := T.eval_eq i z
  have hs (a b : K) : (a-b)^p = a^p-b^p := map_sub σ a b
  unfold err
  rw [hs,mul_sub,mul_sub,sub_add_sub_comm,h₁,h₂,sub_self]
theorem Allowed.left (ht : Allowed T) (h : Critical u f s)
    (hb : degreeOf 0 T.B ≤ 43690) : T.A ≠ 0 := by
  intro he
  let L := s.filter fun z => value z T.B ≠ 0
  have near (z : K) (hz : z ∈ L) : (missed u f z).card ≤ 43690 := by
    obtain ⟨hy,hn⟩ := mem_filter.mp hz
    refine le_trans ?_ ((value_degree z T.B).trans hb)
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
    intro i hi
    have hv := ht.error h.toFamily z hy i
    rw [he,map_zero,Polynomial.eval_zero,zero_mul,zero_add] at hv
    exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ (mem_filter.mp hi).2)
  have hl := Soft.Twist.few_near (h.toFamily.sub (show L ⊆ s from filter_subset ..)) near
  have hm : 85601+p*85601 < (s \ L).card := by
    rw [card_sdiff_of_subset (show L ⊆ s from filter_subset ..),h.size_eq,criticalSize]
    unfold p
    omega
  apply ht.live h
  apply ht.sb.only (by decide) hm
  intro z hz
  exact by_contra fun hn => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn⟩)
theorem thin.few (h : thin n P) (hn : n < p) (he : P ≠ 0) (s : Finset K) :
    (s.filter fun z => value z P = 0).card ≤ n+p*n :=
  le_of_not_gt fun hc => he (h.only hn hc (fun _ hz => (mem_filter.mp hz).2))
def short (T : Line u) := Bounds T 40121 40121 7 7
theorem short.allowed (h : short T) : Allowed T :=
  Bounds.allow h (by decide) (by decide) (by decide) (by decide)
theorem short.live (ht : short T) (h : Critical u f s) : T.A ≠ 0 ∧ T.B ≠ 0 :=
  ⟨ht.allowed.left h ((show degreeOf 0 T.B ≤ 40121 from ht.2.1 0).trans (by decide)),
    ht.allowed.live h⟩
theorem short.thinA (h : short T) : thin 8 T.A :=
  ⟨(show degreeOf 1 T.A ≤ 7 from h.1 1).trans (by decide),h.1 2⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def Primitive (P Q R : Form3) :=
  ∀ F : Form3, F ∣ P → F ∣ Q → F ∣ R → IsUnit F
theorem Primitive.cancel {D M : Form3} (h : Primitive P Q R) (hd : D ≠ 0)
    (hp : D ∣ M*P) (hq : D ∣ M*Q) (hr : D ∣ M*R) : D ∣ M := by
  obtain ⟨a,b,c,hh,h₁,h₂⟩ := UniqueFactorizationMonoid.exists_reduced_factors D hd M
  have hc : c ≠ 0 := left_ne_zero_of_mul (h₁.symm ▸ hd : c*a ≠ 0)
  have hv (T : Form3) (hy : D ∣ M*T) : a ∣ T := by
    apply hh.dvd_of_dvd_mul_left
    rw [←h₁,←h₂,mul_assoc] at hy
    exact (mul_dvd_mul_iff_left hc).mp hy
  rw [←h₁,←h₂]
  exact mul_dvd_mul_left _ ((h a (hv P hp) (hv Q hq) (hv R hr)).dvd)
theorem extract (hn : P ≠ 0) (Q R : Form3) :
    ∃ G A B E : Form3, G ≠ 0 ∧ P = G*A ∧ Q = G*B ∧ R = G*E ∧ Primitive A B E := by
  obtain ⟨a,b,c,hc,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hn Q
  have hcn : c ≠ 0 := left_ne_zero_of_mul (ha.symm ▸ hn : c*a ≠ 0)
  obtain ⟨d,e,g,hg,hd,he⟩ := UniqueFactorizationMonoid.exists_reduced_factors c hcn R
  have hgn : g ≠ 0 := left_ne_zero_of_mul (hd.symm ▸ hcn : g*d ≠ 0)
  refine ⟨g,d*a,d*b,e,hgn,by rw [←mul_assoc,hd,ha],by rw [←mul_assoc,hd,hb],he.symm,?_⟩
  intro F hf hq hr
  have hrel : IsRelPrime F d := fun _ hu hv => hg hv (hu.trans hr)
  exact hc (hrel.dvd_of_dvd_mul_left hf) (hrel.dvd_of_dvd_mul_left hq)
theorem Primitive.site (h : Primitive P Q R) (x : K) :
    look x P ≠ 0 ∨ look x Q ≠ 0 ∨ look x R ≠ 0 := by
  by_contra! hn
  let L := Polynomial.X - Polynomial.C (C x : Form2)
  have f (T : Form3) (he : look x T = 0) : layers.symm L ∣ T := by
    have hw : L ∣ layers T := Polynomial.dvd_iff_isRoot.mpr he
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd layers.symm hw
  have ha := (h _ (f P hn.1) (f Q hn.2.1) (f R hn.2.2)).map layers
  rw [AlgEquiv.apply_symm_apply] at ha
  exact Polynomial.not_isUnit_X_sub_C _ ha
theorem small_factor {m a b : Form3} (hm : m ≠ 0) (h : b = m*a) (i : Fin 3) :
    degreeOf i a ≤ degreeOf i b := deg_le hm (h.trans (mul_comm ..)) i
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
structure Reduced (P Q R : Form3) : Prop where
  prim : Primitive P Q R
  lp : P ≠ 0
  lq : Q ≠ 0
  ca : ∀ i, degreeOf i P ≤ bd3 40121 7 8 i
  cb : ∀ i, degreeOf i Q ≤ bd3 40121 8 7 i
  cr : ∀ i, degreeOf i R ≤ bd3 176546 8 8 i
def defect (u : Words) (P Q R : Form3) (i : I) : Form2 :=
  look (P1.node i) P * feed u i + look (P1.node i) Q * feed' u i - look (P1.node i) R
theorem Reduced.site (h : Reduced P Q R) (u : Words) (i : I) (j : Fin 2) :
    degreeOf j (defect u P Q R i) ≤ 8 := by
  let r : Data 40121 40121 7 7 :=
    (⟨P,(in_space _).mpr h.ca⟩,⟨Q,(in_space _).mpr h.cb⟩,⟨R,(in_space _).mpr h.cr⟩)
  have ht := (in_space _).mp (fits u i r) j
  have hx : bd2 (7+1) (7+1) j = 8 := by fin_cases j <;> rfl
  exact ht.trans_eq hx
theorem Reduced.cost (h : Reduced P Q R) (u : Words) (i : I) (s : Finset K) :
    (s.filter fun z => point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0).card ≤ 8+p*8 := by
  let V := defect u P Q R i
  by_cases hv : V = 0
  · simp [show defect u P Q R i = 0 from hv]
  have hx : encode V ≠ 0 := fun he => hv (encode_zero V ((h.site u i 0).trans_lt (by decide)) he)
  apply le_trans _ ((encode_degree V).trans
    (Nat.add_le_add (h.site u i 0) (Nat.mul_le_mul_left p (h.site u i 1))))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hx Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) V = 0
  rw [point_eq]
  exact (mem_filter.mp hz).2.1
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def matchOn (u : Words) (f : Decoders) (s : Finset K) (P Q R : Form3) :=
  ∀ z ∈ s, ∀ i ∈ zeros u f z, defect u P Q R i = 0
def describes (f : Decoders) (s : Finset K) (P Q R : Form3) :=
  ∀ z ∈ s, value z P * f z + value z Q * primeMap f z = value z R
structure Marked (u : Words) (f : Decoders) (s : Finset K) (P Q R : Form3) : Prop where
  family : Family u f s
  large : 133021931750570104 ≤ s.card
  red : Reduced P Q R
  marked : matchOn u f s P Q R
  law : describes f s P Q R
theorem hit_zero {z : K} {i : I} (hi : i ∈ zeros u f z)
    (he : value z P * f z + value z Q * primeMap f z = value z R) :
    point z (defect u P Q R i) = 0 := by
  have hx : point z (feed u i) = u 0 i + z*u 1 i := by simp [point,feed]
  have hy : point z (feed' u i) = (u 0 i + z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) - (u 0 i + z * u 1 i) = 0 from
      (mem_filter.mp hi).2)
  have hv := congrArg (Polynomial.eval (P1.node i)) he
  unfold primeMap at hv
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Soft.Twist.conjugate,ha,
    eval_value,eval_value,eval_value] at hv
  rw [defect,map_sub,map_add,map_mul,map_mul,hx,hy,hv,sub_self]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
def up : Form3 →+* Form := eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
def down : Form →+* Form3 := eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,0,0]
def row (P Q R : Form3) : Form := up P*MvPolynomial.X 3 + up Q*MvPolynomial.X 4 - up R
@[simp] theorem down_up (P : Form3) : down (up P) = P := by
  suffices down.comp up = RingHom.id _ from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [up,down]
  · intro j; fin_cases j <;> simp [up,down]
theorem up_ne (hp : P ≠ 0) : up P ≠ 0 := by
  intro h
  exact hp (by rw [←down_up P,h,map_zero])
theorem up_values (P : Form3) : WeightCap values 0 (up P) := by
  have h : WeightCap (fun _ => 0) 0 P := by
    intro j _
    simp [Finsupp.weight_eq_sum]
  apply h.substitute
  · intro c; simp only [up,eval₂Hom_C]; exact WeightCap.const _
  · intro j; fin_cases j <;> simp [up] <;> exact WeightCap.var _
theorem independent (h : WeightCap values 0 F) (j : Fin 5) (hj : j = 3 ∨ j = 4) :
    pderiv j F = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h'
  obtain ⟨e,he,hj'⟩ := coord_term h'
  have hx := h e he
  rw [val_wt] at hx
  rcases hj with rfl|rfl <;> omega
theorem row_y (P Q R : Form3) : pderiv 3 (row P Q R) = up P := by
  have he (S : Form3) := independent (up_values S) 3 (.inl rfl)
  simp [row,he,pderiv_X]
theorem row_w (P Q R : Form3) : pderiv 4 (row P Q R) = up Q := by
  have he (S : Form3) := independent (up_values S) 4 (.inr rfl)
  simp [row,he,pderiv_X]
theorem row_down (P Q R : Form3) : down (row P Q R) = -R := by
  rw [row,map_sub,map_add,map_mul,map_mul,down_up,down_up,down_up]
  simp [down]
theorem row_ne (hp : P ≠ 0) (Q R : Form3) : row P Q R ≠ 0 := by
  intro he
  exact up_ne hp (by rw [←row_y P Q R,he,map_zero])
theorem row_values (hp : P ≠ 0) (Q R : Form3) :
    weightedTotalDegree values (row P Q R) = 1 := by
  have hv : WeightCap values 1 (row P Q R) :=
    (((up_values P).mul (WeightCap.var 3)).add
      ((up_values Q).mul (WeightCap.var 4))).sub ((up_values R).mono (by decide))
  have h := cap_iff.mp hv
  by_contra hn
  have he := independent (cap_iff.mpr (show weightedTotalDegree values (row P Q R) ≤ 0
    from by omega)) 3 (.inl rfl)
  rw [row_y] at he
  exact up_ne hp he
theorem joint_pos (hp : P ≠ 0) (Q R : Form3) : 1 ≤ weightedTotalDegree joint (row P Q R) := by
  rw [←row_values hp Q R]
  exact cap_iff.mp ((cap_iff.mpr le_rfl).decrease _ (by intro i;fin_cases i <;> decide))
theorem up_joint (hp : WeightCap seeds n P) : WeightCap joint n (up P) := by
  apply hp.substitute
  · intro c; simp only [up,eval₂Hom_C]; exact WeightCap.const _
  · intro j; fin_cases j <;> simp [up] <;> exact WeightCap.var _
theorem seed_box (hp : ∀ i, degreeOf i P ≤ bd3 d a b i) : WeightCap seeds (a+b) P := by
  intro j hj
  rw [seed_wt]
  exact Nat.add_le_add (degreeOf_le_iff.mp (hp 1) _ hj) (degreeOf_le_iff.mp (hp 2) _ hj)
theorem joint_le (h : Reduced P Q R) : weightedTotalDegree joint (row P Q R) ≤ 16 := by
  apply cap_iff.mp
  exact (((up_joint (seed_box h.ca)).mul (WeightCap.var 3)).add
    ((up_joint (seed_box h.cb)).mul (WeightCap.var 4))).sub (up_joint (seed_box (a:=8) (b:=8) h.cr))
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem Reduced.sa (h : Reduced P Q R) : thin 8 P :=
  ⟨(show degreeOf 1 P ≤ 7 from h.ca 1).trans (by decide),h.ca 2⟩
theorem Reduced.sb (h : Reduced P Q R) : thin 8 Q :=
  ⟨h.cb 1,(show degreeOf 2 Q ≤ 7 from h.cb 2).trans (by decide)⟩
theorem Reduced.sr (h : Reduced P Q R) : thin 8 R := ⟨h.cr 1,h.cr 2⟩
def widthPair (P Q : Form3) := max (degreeOf 0 P) (degreeOf 0 Q)
theorem Marked.height (h : Marked u f s P Q R) :
    degreeOf 0 R ≤ 131071 + widthPair P Q := by
  rw [←natDegree_finSuccEquiv,Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  let r := (layers R).coeff n
  have ha : degreeOf 0 r ≤ 8 := (degreeOf_coeff_finSuccEquiv R 0 n).trans h.red.sr.1
  have hb : degreeOf 1 r ≤ 8 := (degreeOf_coeff_finSuccEquiv R 1 n).trans h.red.sr.2
  apply encode_zero r (ha.trans_lt (by decide))
  by_contra he
  have hx : s.card ≤ (encode r).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) r = 0
    rw [point_eq]
    have hd := Soft.poly_bound h.family z hz
    have hd' : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hd
    have hr : (value z R).natDegree ≤ 131071 + widthPair P Q := by
      rw [←h.law z hz,add_comm 131071]
      exact (Polynomial.natDegree_add_le ..).trans (max_le
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add ((value_degree z P).trans (le_max_left ..)) hd))
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add ((value_degree z Q).trans (le_max_right ..)) hd')))
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_lt hn)
    rw [value_apply,Polynomial.coeff_map] at hc
    exact hc
  exact (by decide +kernel : ¬133021931750570104 ≤ 8+p*8)
    (h.large.trans (hx.trans ((encode_degree r).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))))
theorem low_collapse (h : Family u f s) (hh : 133021931750570104 ≤ s.card)
    (hp : thin 25 P) (hq : thin 25 Q) (he : ∀ z ∈ s, value z P * f z = value z Q) :
    P = 0 ∧ Q = 0 := by
  have hs : 25+p*25 < s.card := lt_of_lt_of_le (by decide +kernel) hh
  have hx : ∀ z ∈ s, value z P = 0 := by
    by_contra! hn
    have hc := Soft.rational_count h (g:=fun z => value z P) hn hp.low
      (Soft.Twist.low_eq hq.low he)
    exact (by decide +kernel : ¬133021931750570104 ≤ max 128399
      (10 * max (25+p*25) (25+p*25+1))) (hh.trans hc)
  refine ⟨hp.only (by decide) hs hx,hq.only (by decide) hs (fun z hz => ?_)⟩
  rw [←he z hz,hx z hz,zero_mul]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
def xOnly : Fin 3 → ℕ := ![1,0,0]
theorem lower_deg (hp : WeightCap (height d) n F) : degreeOf 0 (down F) ≤ n := by
  have hx : WeightCap xOnly n (down F) := by
    apply hp.substitute
    · intro c; simp only [down,eval₂Hom_C]; exact WeightCap.const _
    · intro j;fin_cases j <;> simp [down]
      all_goals first | exact WeightCap.zero | exact WeightCap.var _
  apply degreeOf_le_iff.mpr
  intro i hi
  simpa [xOnly,Finsupp.weight_eq_sum,Fin.sum_univ_succ] using hx _ hi
theorem lower_seeds (hp : WeightCap joint n F) : WeightCap seeds n (down F) := by
  apply hp.substitute
  · intro c; simp only [down,eval₂Hom_C]; exact WeightCap.const _
  · intro j;fin_cases j <;> simp [down]
    all_goals first | exact WeightCap.zero | exact WeightCap.var _
theorem row_cost (hp : WeightCap joint n (row P Q R)) :
    WeightCap seeds (n-1) P ∧ WeightCap seeds (n-1) Q ∧ WeightCap seeds n R := by
  have ha := lower_seeds (hp.pd 3)
  have hb := lower_seeds (hp.pd 4)
  have hc := (lower_seeds hp).neg
  rw [row_y,down_up] at ha
  rw [row_w,down_up] at hb
  rw [row_down,neg_neg] at hc
  exact ⟨ha,hb,hc⟩
theorem lower_height (hw : 21905 ≤ widthPair P Q) :
    131071+21905 ≤ weightedTotalDegree (height 131071) (row P Q R) := by
  let h := weightedTotalDegree (height 131071) (row P Q R)
  have hc : WeightCap (height 131071) h (row P Q R) := cap_iff.mpr le_rfl
  have ha := lower_deg (hc.pd 3)
  have hb := lower_deg (hc.pd 4)
  rw [row_y,down_up] at ha
  rw [row_w,down_up] at hb
  have hl : 21905 ≤ h-131071 := hw.trans (max_le ha hb)
  change _ ≤ h
  omega
end Koala73.Slices.Cut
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
variable {H B ℓ : ℕ}
abbrev Axis := JetVariable 1
abbrev At := Axis → Generic
abbrev Space (A : Type*) [CommRing A] := MvPolynomial Axis A
abbrev JetRing := Space Generic
abbrev Series := Space (Polynomial K)
abbrev gen := MvPolynomial.map (σ := Axis) toGeneric
def jet (f : Decoders) (z : K) : Axis → Polynomial K
  | none => f z
  | some j => Polynomial.C (if j = 0 then z else z^2130706433)
abbrev atJet (f : Decoders) (z : K) := toGeneric ∘ jet f z
theorem atJet_inj (f : Decoders) : Function.Injective (atJet f) := by
  intro a b he
  apply (toGeneric.comp Polynomial.C).injective
  simpa only [atJet,Function.comp_apply,jet,ite_true,RingHom.comp_apply] using congrFun he (some 0)
def group : Axis → Fin 2
  | none => 0
  | some _ => 1
def weights (H B : ℕ) : Axis → ℕ
  | none => B
  | some _ => H
abbrev Seg := Blocks group
abbrev ProductRing := MvPolynomial Seg Generic
structure Scale (H B : ℕ) : Prop where
  x : 0 < H
  y : 0 < B
  sum : H+B < 2130706433
theorem Scale.pos (h : Scale H B) (i : Axis) : 0 < weights H B i := by
  cases i
  · exact h.y
  · exact h.x
theorem Scale.small (h : Scale H B) (i : Axis) : (weights H B i : Generic) ≠ 0 := by
  intro he
  have hn := (CharP.cast_eq_zero_iff Generic 2130706433 _).mp he
  apply Nat.not_dvd_of_pos_of_lt (h.pos _) _ hn
  have := h.sum
  cases i <;> simp only [weights] <;> omega
theorem axis_size : Nat.card Axis = 3 := by
  rw [Nat.card_eq_fintype_card]; simp [Axis,JetVariable]
theorem bill : GraphBill group 3 := by
  intro n
  let b : Fin 2 → ℕ := fun i => if i=0 then 1 else 2
  have he : (∏ i, (n + Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
      ∏ i, (n + b i).choose (b i) := by
    apply prod_congr rfl
    intro i _
    have h : Fintype.card (Block group i) = b i := by fin_cases i <;> decide +kernel
    rw [h]
  rw [axis_size]
  refine le_trans (le_of_eq ?_) (show (∏ i, (n + b i).choose (b i)) ≤ _ from ?_)
  · convert he using 1
    simp only [←Nat.card_eq_fintype_card]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  norm_num [b]
  have ht := Nat.add_one_mul_choose_eq (n+2) 2
  rw [show n+3=n+2+1 by omega,mul_comm 3]
  exact (Nat.mul_le_mul_right _ (show n+1 ≤ n+2+1 by omega)).trans_eq ht
def limit (H B : ℕ) (ℓ : ℕ := 389397) : ℕ := (3 + max (85598 / B) ℓ) * (H*B)
theorem default_limit : limit H B = 389400 * (H*B) := by
  unfold limit
  rw [max_eq_right (show 85598 / B ≤ 389397 from (Nat.div_le_self _ _).trans (by decide))]
def scaleRate (H B ℓ i : ℕ) : ℕ := if i=3 then H*B+2 else limit H B ℓ
theorem Scale.aux (h : Scale H B) : 0 < H*B ∧ H ≤ H*B ∧ B ≤ H*B := by
  exact ⟨Nat.mul_pos h.x h.y,Nat.le_mul_of_pos_right H h.y,Nat.le_mul_of_pos_left B h.x⟩
theorem Scale.rate (h : Scale H B) (i : ℕ) : H*B+2 ≤ scaleRate H B ℓ i := by
  have := h.aux.1
  unfold scaleRate limit
  rw [Nat.add_mul]
  split <;> omega
theorem lift_cost {p : JetRing} {a b w e : ℕ} (h : Limits a b w p)
    (hz : B*a ≤ e) (hy : H*b ≤ e) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ e ∧ seg group Q = pull (weights H B) c p := by
  refine seg_lift (fun i => WeightCap.power ?_ c)
  fin_cases i
  · refine ((h.label.scale _).mono hz).decrease _ ?_
    rintro (_|j) <;> simp [colour,group,fee,weights]
  · refine ((h.jets.scale _).mono hy).decrease _ ?_
    rintro (_|j) <;> simp [colour,group,fee,weights]
structure Grid (f : Decoders) (s : Finset K) (H B L : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated L (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ s, project (weights H B) c x = atJet f z
  scale : Scale H B
end Koala73.Slices.PairSeed
end
end
