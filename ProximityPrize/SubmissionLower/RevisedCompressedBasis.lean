import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.Localization.FractionRing

set_option linter.all false
set_option Elab.async false

section UnitRevisedCompressedBasis
/-!
A lower degree bound for the evaluation of a spanning family.

Write m = d - t and λ = n + k - 2T. Use the two Popov forms only
to order s ≤ m. A power of Y through degree m can be corrected
modulo the s-th power of the matching divisor by subtracting a
polynomial of degree at most s in Y. Expand the correction in the
Popov basis and discard the polynomial parts of its coefficients.
Those parts already evaluate to multiples of the divisor. What
remains has degree at infinity at most sλ after division. The
original power has the same bound as soon as mk ≤ s(T + λ).
The small Popov family and the corrected powers span, so this
shortening preserves all the linear systems used on the curve.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.RevisedCompression
open Polynomial
open scoped Polynomial Classical
variable {L : Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)

def Short (z : F) (b : ℕ) : Prop :=
  ∃ d v : L[X], d ≠ 0 ∧ v.natDegree ≤ d.natDegree + b ∧ ι d * z = ι v

variable {b c : ℕ} {u v : BaseField L}
theorem small {x : L[X]} (h : x.natDegree ≤ b) : Short (ι x) b :=
  ⟨1,x,one_ne_zero,by simpa using h,by simp⟩
theorem Short.mul (hu : Short u b) (hv : Short v c) : Short (u*v) (b+c) := by
  obtain ⟨x,y,hx,hy,hu⟩ := hu
  obtain ⟨z,w,hz,hw,hv⟩ := hv
  refine ⟨x*z,y*w,mul_ne_zero hx hz,?_,?_⟩
  · rw [natDegree_mul hx hz]
    exact natDegree_mul_le.trans (by omega)
  rw [map_mul,map_mul,←hu,←hv]
  ring
theorem Short.add (hu : Short u b) (hv : Short v b) : Short (u+v) b := by
  obtain ⟨x,y,hx,hy,hu⟩ := hu
  obtain ⟨z,w,hz,hw,hv⟩ := hv
  refine ⟨x*z,y*z+x*w,mul_ne_zero hx hz,?_,?_⟩
  · rw [natDegree_mul hx hz]
    exact natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  rw [map_mul,map_add,map_mul,map_mul,←hu,←hv]
  ring
theorem Short.sub (hu : Short u b) (hv : Short v b) : Short (u-v) b := by
  rw [sub_eq_add_neg]
  obtain ⟨d,w,hd,hw,hv⟩ := hv
  exact hu.add ⟨d,-w,hd,by rwa [natDegree_neg],by rw [mul_neg,hv,map_neg]⟩
theorem Short.poly {x : L[X]} (h : Short (ι x) b) : x.natDegree ≤ b := by
  obtain ⟨d,w,hd,hw,h⟩ := h
  rw [← map_mul] at h
  have he : d*x=w := IsFractionRing.injective L[X] F h
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rw [←he,natDegree_mul hd hx] at hw
  omega

theorem decompose (z : F) : ∃ q : L[X], Short (z-ι q) 0 := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective L[X] z
  have hn := nonZeroDivisors.ne_zero hy
  have hv : ι y ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr hn
  refine ⟨x / y,y,x % y,hn,natDegree_le_of_degree_le ?_,?_⟩
  · rw [Nat.add_zero]
    exact (degree_mod_lt _ hn).le.trans degree_le_natDegree
  rw [mul_sub,mul_div_cancel₀ _ hv,← map_mul,←map_sub]
  exact congrArg ι (by rw [sub_eq_iff_eq_add,EuclideanDomain.mod_add_div])


variable {ι₀ : Type*}
structure Evaluations (L : Type*) [Field L] (ι₀ : Type*) where
  use : ι₀ → Poly4 L →ₐ[BaseField L] BaseField L
  root : ι₀ → L[X]
  nonzero : ∀ i, root i ≠ 0

def Evaluations.atP (a : Evaluations L ι₀) (i : ι₀) (p : U) : F :=
  a.use i p / ι (a.root i)
def Evaluations.vanish (a : Evaluations L ι₀) (p : U) : Prop :=
  ∀ i, ∃ q : L[X], a.atP i p = ι q
def Evaluations.ready (a : Evaluations L ι₀) (h : ℕ) (p : U) : Prop :=
  a.vanish p ∧ ∀ i, Short (a.atP i p) h

variable {a : Evaluations L ι₀} {p q : Poly4 L} {h : ℕ}
@[simp] theorem eval_sum (a : Evaluations L ι₀) (i : ι₀) (p q : U) :
    a.atP i (p+q) = a.atP i p + a.atP i q := by simp [Evaluations.atP,add_div]
@[simp] theorem eval_sub (a : Evaluations L ι₀) (i : ι₀) (p q : U) :
    a.atP i (p-q) = a.atP i p - a.atP i q := by simp [Evaluations.atP,sub_div]
@[simp] theorem eval_smul (a : Evaluations L ι₀) (i : ι₀) (p : U) (x : F) :
    a.atP i (x • p) = x * a.atP i p := by simp [Evaluations.atP,smul_eq_mul,mul_div_assoc]
theorem Evaluations.vanish.add (hp : a.vanish p) (hq : a.vanish q) : a.vanish (p+q) := by
  intro i
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x+y,by rw [eval_sum,hx,hy,map_add]⟩
theorem Evaluations.vanish.sub (hp : a.vanish p) (hq : a.vanish q) : a.vanish (p-q) := by
  intro i
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x-y,by rw [eval_sub,hx,hy,map_sub]⟩
theorem Evaluations.vanish.smul (hp : a.vanish p) (x : L[X]) : a.vanish (ι x • p) := by
  intro i
  obtain ⟨y,hy⟩ := hp i
  exact ⟨x*y,by rw [eval_smul,hy,map_mul]⟩
theorem vzero : a.vanish 0 := fun _ => ⟨0,by simp [Evaluations.atP]⟩
theorem szero : Short (0:F) h := ⟨1,0,one_ne_zero,by simp,by simp⟩

theorem shorten {S : Set U} (hS : ∀ x ∈ S, a.ready h x)
    (hp : p ∈ Submodule.span F S) :
    ∃ r ∈ Submodule.span F S, a.vanish r ∧ ∀ i, Short (a.atP i (p-r)) h := by
  suffices hh : ∀ c : F, ∃ r ∈ Submodule.span F S, a.vanish r ∧
      ∀ i, Short (a.atP i (c • p-r)) h from by simpa using hh 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    intro c
    obtain ⟨q,hq⟩ := decompose c
    refine ⟨ι q • x,Submodule.smul_mem _ _ (Submodule.subset_span hx),
      (hS x hx).1.smul q,fun i => ?_⟩
    rw [←sub_smul,eval_smul]
    simpa using hq.mul ((hS x hx).2 i)
  | zero =>
    intro c
    exact ⟨0,Submodule.zero_mem _,vzero,fun i => by simpa [Evaluations.atP] using
      (szero (L:=L) (h:=h))⟩
  | add x y _ _ hx hy =>
    intro c
    obtain ⟨p,hp,hp',hp''⟩ := hx c
    obtain ⟨q,hq,hq',hq''⟩ := hy c
    refine ⟨p+q,Submodule.add_mem _ hp hq,hp'.add hq',fun i => ?_⟩
    rw [smul_add,add_sub_add_comm,eval_sum]
    exact (hp'' i).add (hq'' i)
  | smul b x _ hx =>
    intro c
    rw [← mul_smul]
    exact hx (c*b)

local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)
def pairs (v w : L[X] × L[X]) (s : ℕ) : Finset U :=
  (shiftedIndex s 0 0 0).image (shiftedGen v w s 0)

def powers (L : Type*) [Field L] (d : ℕ) : Set (Poly4 L) :=
  {u | ∃ i ≤ d, u = (MvPolynomial.X 0)^i}
theorem base_coeff (x : L[X]) (i : ℕ) :
    linFormY (1,-x) ^ i = (Y-MvPolynomial.C (ι x))^i := by
  simp [linFormY,sub_eq_add_neg]
theorem pairs_span {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0) (s : ℕ) :
    Submodule.span F (pairs r t s : Set U) = Submodule.span F (powers L s) := by
  have he : (pairs ((1,0) : L[X] × L[X]) (0,1) s : Set U) = powers L s := by
    ext x
    rw [pairs,Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,j,k,l⟩,hi,rfl⟩
      simp only [mem_shiftedIndex,Nat.sub_zero] at hi
      have : j = 0 := by omega
      have : k = 0 := by omega
      have : l = 0 := by omega
      subst j k l
      exact ⟨i,hi.1,by simp [shiftedGen,linFormY]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(i,0,0,0),by simp [mem_shiftedIndex,hi],by simp [shiftedGen,linFormY]⟩
  rw [←he,pairs,pairs,shiftedGen_span_eq_support4Cap_span hd (Nat.zero_le _)]
  exact (shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) (Nat.zero_le s)).symm

theorem shift_in_span (x : L[X]) {i s : ℕ} (hi : i ≤ s) :
    (Y - MvPolynomial.C (ι x))^i ∈ Submodule.span F (powers L s) := by
  rw [← pairs_span (r:=(1,-x)) (t:=(0,1)) (by simp)]
  have he : shiftedGen (1,-x) (0,1) s 0 (i,0,0,0) = (Y-MvPolynomial.C (ι x))^i := by
    simp [shiftedGen,linFormY,sub_eq_add_neg]
  exact Submodule.subset_span (Finset.mem_image.mpr
    ⟨_,by simp [mem_shiftedIndex,hi],he⟩)

theorem poly_eval (a : Evaluations L ι₀) {p : U}
    (hp : ∀ i, ∃ y, a.use i p = ι (a.root i * y)) : a.vanish p := by
  intro i
  obtain ⟨y,hy⟩ := hp i
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i)
  exact ⟨y,by simp [Evaluations.atP,hy,hn]⟩

theorem shift_vanish {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s j : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s) (hj : s ≤ j) (c : L[X]) :
    a.vanish (ι c • ((Y-MvPolynomial.C (ι x))^j)) := by
  apply poly_eval
  intro i
  obtain ⟨w,hw⟩ := (hx i).trans (pow_dvd_pow (f i-x) hj)
  have he : a.use i (MvPolynomial.C (ι x)) = ι x := (a.use i).commutes _
  refine ⟨w*c,?_⟩
  rw [←mul_assoc,←hw,map_mul,map_pow,map_sub,map_smul,smul_eq_mul,map_pow,map_sub,ha,he,mul_comm]


theorem bin_shift {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s) (n : ℕ) :
    ∃ z ∈ Submodule.span F (powers L s), a.vanish (Y^n-z) := by
  let c : ℕ → L[X] := fun j => x^(n-j)*n.choose j
  let term : ℕ → U := fun j => ι (c j) • ((Y-MvPolynomial.C (ι x))^j)
  have he : Y^n = ∑ j ∈ Finset.range (n+1), term j := by
    conv => lhs; arg 1; rw [←sub_add_cancel Y (MvPolynomial.C (ι x))]
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [term,c,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_natCast,map_pow]
    ring
  rw [he]
  generalize Finset.range (n+1) = t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simpa using (vzero (a:=a))⟩
  | @insert j t hj ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    rw [Finset.sum_insert hj]
    by_cases hj : s ≤ j
    · exact ⟨z,hz,by rw [add_sub_assoc]; exact (shift_vanish ha hx hj (c j)).add hz'⟩
    · exact ⟨term j+z,Submodule.add_mem _ (Submodule.smul_mem _ _
        (shift_in_span x (le_of_not_ge hj))) hz,by rwa [add_sub_add_left_eq_sub]⟩

theorem correct {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s : ℕ} (hx : ∀ i, a.root i ∣ (f i-x)^s)
    {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0)
    (hs : ∀ z ∈ pairs r t s, a.ready h z)
    (n : ℕ) (hn : ∀ i, Short (a.atP i (Y^n)) h) :
    ∃ z ∈ Submodule.span F (powers L s), a.ready h (Y^n-z) := by
  obtain ⟨z,hz,hz'⟩ := bin_shift ha hx n
  rw [←pairs_span hd] at hz
  obtain ⟨v,hv,hv',hv''⟩ := shorten (S:=(pairs r t s : Set U)) hs hz
  refine ⟨z-v,?_,?_,?_⟩
  · rw [←pairs_span hd]
    exact Submodule.sub_mem _ hz hv
  · convert hz'.add hv' using 1
    ring
  intro i
  rw [eval_sub]
  exact (hn i).sub (hv'' i)

theorem compressed_powers {x : L[X]} {f : ι₀ → L[X]} (ha : ∀ i, a.use i Y = ι (f i))
    {s m : ℕ} (hm : s ≤ m) (hx : ∀ i, a.root i ∣ (f i-x)^s)
    {r t : L[X] × L[X]} (hd : r.1*t.2-r.2*t.1 ≠ 0)
    (hs : ∀ z ∈ pairs r t s, a.ready h z)
    (hn : ∀ n ≤ m, ∀ i, Short (a.atP i (Y^n)) h) :
    ∃ B : Finset U, (∀ z ∈ B, a.ready h z) ∧
       Submodule.span F (B : Set U) = Submodule.span F (powers L m) := by
  let G := pairs r t s
  have he : Submodule.span F (G : Set U) = Submodule.span F (powers L s) := pairs_span hd _
  have aux (i : Fin (m+1)) := correct ha hx hd hs i.val (hn i.val (by omega))
  choose z hz hy using aux
  let H : Fin (m+1) → U := fun i => Y^i.val-z i
  let B := G ∪ Finset.univ.image H
  refine ⟨B,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact hs p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hy i

  apply le_antisymm
  · have hs' : Submodule.span F (powers L s) ≤ Submodule.span F (powers L m) := by
      apply Submodule.span_mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,hi.trans hm,rfl⟩
    apply Submodule.span_le.mpr
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · apply hs'
      rw [←he]
      exact Submodule.subset_span hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.val,by omega,rfl⟩) (hs' (hz i))
  have hs' : Submodule.span F (powers L s) ≤ Submodule.span F (B : Set U) := by
    rw [←he]
    exact Submodule.span_mono fun p hp => Finset.mem_union_left _ hp
  apply Submodule.span_le.mpr
  rintro p ⟨i,hi,rfl⟩
  let j : Fin (m+1) := ⟨i,by omega⟩
  have hj : H j ∈ Submodule.span F (B : Set U) := Submodule.subset_span
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  exact (sub_add_cancel (Y^i) (z j)) ▸ (Submodule.add_mem _ hj (hs' (hz j)) :
    Y^i-z j+z j ∈ Submodule.span F (B : Set U))


def tailset (L : Type*) [Field L] (t u w : ℕ) : Finset (Poly4 L) :=
  (shiftedIndex t t u w).image (shiftedGen (1,0) (0,1) t t)

theorem span_mul {S : Set U} (N : Submodule F U) (x : U)
    (hx : ∀ q ∈ S, q*x ∈ N) (p : U) (hp : p ∈ Submodule.span F S) : p*x ∈ N := by
  induction hp using Submodule.span_induction with
  | mem q hq => exact hx _ hq
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact N.add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact N.smul_mem c hy

theorem product_span {d t u w : ℕ} (htd : t ≤ d)
    {B : Finset U} (hB : Submodule.span F (B : Set U) = Submodule.span F (powers L (d-t))) :
    Submodule.span F (Finset.image₂ (· * ·) B (tailset L t u w) : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0) := by
  rw [←shiftedGen_span_eq_support4Cap_span (a:=((1,0) : L[X] × L[X]))
    (b:=(0,1)) (by simp) htd]
  apply le_antisymm <;> apply Submodule.span_le.mpr

  · intro p hp
    obtain ⟨z,hz,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
    obtain ⟨⟨a,r,j,l⟩,ha,rfl⟩ := Finset.mem_image.mp hb
    simp only [mem_shiftedIndex] at ha
    have h : a = 0 := by omega
    subst a
    have hz' : z ∈ Submodule.span F (powers L (d-t)) := hB ▸ Submodule.subset_span hz
    refine span_mul _ _ ?_ _ hz'
    rintro q ⟨i,hi,rfl⟩
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨(i,r,j,l),mem_shiftedIndex.mpr ⟨hi,ha.2⟩,by simp [shiftedGen,linFormY,mul_assoc]⟩)
  intro p hp
  obtain ⟨⟨i,r,j,l⟩,hi,rfl⟩ := Finset.mem_image.mp hp
  have hc := mem_shiftedIndex.mp hi
  have hi' : Y^i ∈ Submodule.span F (B : Set U) := by
    rw [hB]
    exact Submodule.subset_span ⟨i,hc.1,rfl⟩
  let v : U := shiftedGen (1,0) (0,1) t t (0,r,j,l)
  have hv : v ∈ tailset L t u w := Finset.mem_image.mpr
    ⟨(0,r,j,l),mem_shiftedIndex.mpr ⟨Nat.zero_le _,hc.2⟩,rfl⟩
  rw [show shiftedGen ((1,0) : L[X] × L[X]) (0,1) d t (i,r,j,l) = Y^i * v by
    simp [v,shiftedGen,linFormY,mul_assoc]]
  exact span_mul _ _ (fun q hq => Submodule.subset_span
    (Finset.mem_image₂.mpr ⟨q,hq,v,hv,rfl⟩)) _ hi'


theorem ready_of_eval {p : U} (a : Evaluations L ι₀)
    (hp : ∀ i, ∃ y : L[X], a.use i p = ι (a.root i * y) ∧ y.natDegree ≤ h) :
    a.ready h p := by
  refine ⟨poly_eval a fun i => ?_,fun i => ?_⟩
  · obtain ⟨y,hy,_⟩ := hp i
    exact ⟨y,hy⟩
  obtain ⟨y,hy,hd⟩ := hp i
  exact ⟨a.root i,a.root i*y,a.nonzero i,natDegree_mul_le.trans (Nat.add_le_add_left hd _),by
    simp [Evaluations.atP,hy,(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
      (a.nonzero i)]⟩

theorem Evaluations.ready.unwrap (hp : a.ready h p) (i : ι₀) :
    ∃ y : L[X], a.use i p = ι (a.root i * y) ∧ y.natDegree ≤ h := by
  obtain ⟨y,hy⟩ := hp.1 i
  refine ⟨y,?_,Short.poly (hy ▸ hp.2 i)⟩
  rw [map_mul,mul_comm]
  exact (div_eq_iff ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
    (a.nonzero i))).mp hy

def jet (f : L[X]) (z : F) : U →ₐ[F] F :=
  MvPolynomial.aeval ![ι f,ι f.derivative,ι (hasseDeriv 2 f),z]

theorem tail_jet {t u w k : ℕ} (p : U) (hp : p ∈ tailset L t u w)
    (f : L[X]) (hf : f.natDegree ≤ k) (z : F) :
    ∃ q : L[X], jet f z p = ι q ∧ q.natDegree ≤ k*t := by
  obtain ⟨⟨a,r,j,l⟩,ha,rfl⟩ := Finset.mem_image.mp hp
  simp only [mem_shiftedIndex] at ha
  have h : a = 0 := by omega
  subst a
  refine ⟨f^r * f.derivative^j * (hasseDeriv 2 f)^l,?_,?_⟩
  · exact (shiftedGen_aeval_jet (1,0) (0,1) t t (0,r,j,l) f z).trans (by simp)
  have hj : f.derivative.natDegree ≤ k := by have := natDegree_derivative_le f; omega
  have hl : (hasseDeriv 2 f).natDegree ≤ k := by have := hasseDeriv2_natDegree_le f; omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add_right natDegree_mul_le _).trans
  rw [natDegree_pow,natDegree_pow,natDegree_pow]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left r hf) (Nat.mul_le_mul_left j hj))
     (Nat.mul_le_mul_left l hl)).trans
  rw [←add_mul,←add_mul,mul_comm]
  exact Nat.mul_le_mul_left k ha.2.1

variable {n k T : ℕ} {node word : Fin n → L}

theorem compressed {s d t u w : ℕ} (hnode : Function.Injective node)
    (B : PopovBasis k node word) (hge : T ≤ rowWt k B.a)
    (htd : t ≤ d) (hs : s ≤ d-t) (hks : (d-t)*k ≤ s*(T+(n+k-2*T))) :
    ∃ M : Finset U, (Submodule.span F (M : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ {S : Finset (Fin n)}, T ≤ S.card → ∀ {f : L[X]}, f.natDegree ≤ k →
      (∀ i ∈ S, f.eval (node i) = word i) → ∀ (z : F) (p : U), p ∈ M →
        ∃ q : L[X], jet f z p = ι (subVanishPoly node S ^ s * q) ∧
          q.natDegree ≤ (n+k-2*T)*s+k*t := by
  let I := {v : Finset (Fin n) × L[X] × F // T ≤ v.1.card ∧ v.2.1.natDegree ≤ k ∧
    ∀ i ∈ v.1, v.2.1.eval (node i) = word i}
  let a : Evaluations L I :=
    ⟨fun i => jet i.val.2.1 i.val.2.2,fun i => subVanishPoly node i.val.1 ^ s,
      fun i => pow_ne_zero _ (subVanishPoly_ne_zero _ _)⟩
  let f : I → L[X] := fun i => i.val.2.1
  have ha (i : I) : a.use i Y = ι (f i) := by simp [a,jet,f]
  have hx (i : I) : a.root i ∣ (f i-B.W)^s := by
    refine pow_dvd_pow_of_dvd (subVanishPoly_dvd_of_eval_eq_zero hnode ?_) s
    intro j hj
    rw [Polynomial.eval_sub,B.W_eval,show (f i).eval (node j) = word j from i.property.2.2 j hj,sub_self]
  have hb (p : U) (hp : p ∈ pairs B.a B.b s) : a.ready ((n+k-2*T)*s) p := by
    apply ready_of_eval
    intro v
    obtain ⟨⟨i,r,j,l⟩,hi,rfl⟩ := Finset.mem_image.mp hp
    have hc := mem_shiftedIndex.mp hi
    obtain ⟨q,hq,hq'⟩ := B.branchB_shifted_term_factor hnode hge v.property.1
      v.property.2.1 v.property.2.2 (d:=s) (t:=0) hc.1 hc.2.1
    refine ⟨q,?_,by simpa using hq'⟩
    exact (shiftedGen_aeval_jet B.a B.b s 0 (i,r,j,l) (f v) v.val.2.2).trans (congrArg ι hq)
  have hn (j : ℕ) (hj : j ≤ d-t) (i : I) : Short (a.atP i (Y^j)) ((n+k-2*T)*s) := by
    refine ⟨a.root i,(f i)^j,a.nonzero i,?_,?_⟩
    · change _ ≤ (subVanishPoly node i.val.1 ^ s).natDegree + _
      rw [natDegree_pow,natDegree_pow,subVanishPoly_natDegree]
      apply (Nat.mul_le_mul hj i.property.2.1).trans
      apply hks.trans
      rw [mul_add,mul_comm s (n+k-2*T)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ i.property.1) _
    rw [Evaluations.atP,map_pow (a.use i),ha,map_pow ι (f i),mul_comm]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i))
  obtain ⟨G,hG,hG'⟩ := compressed_powers ha hs hx B.det_ne_zero hb hn
  refine ⟨Finset.image₂ (· * ·) G (tailset L t u w),product_span htd hG',?_⟩
  intro S hS g hg hm z p hp
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_image₂.mp hp
  let i : I := ⟨(S,g,z),hS,hg,hm⟩
  obtain ⟨x,hx,hx'⟩ := (hG _ hb).unwrap i
  obtain ⟨y,hy,hy'⟩ := tail_jet c hc g hg z
  refine ⟨x*y,?_,natDegree_mul_le.trans (Nat.add_le_add hx' hy')⟩
  rw [map_mul,hy,←mul_assoc,map_mul]
  exact congrArg (· * ι y) hx

end Koala7014.ShiftedBasis.RevisedCompression
end
end UnitRevisedCompressedBasis

section UnitRevisedOverlapBasis
/-!
Interpolation using a set of decoders of minimum total overlap.

For m+1 selected decoders, Cauchy–Schwarz bounds the sum of pairwise
overlaps from below. Exchanging a selected decoder with any outside
decoder cannot decrease that sum. This forces a large common divisor
in the evaluations of the Lagrange basis at every outside decoder.
On the selected decoders the evaluations have only one nonzero entry.
In either case dividing by the common factor leaves a short family.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.RevisedCompression
open Polynomial Finset
open scoped Polynomial Classical
variable {L α : Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)

abbrev Bucket := Finset (Fin 262144)

def shared (A : α → Bucket) (x y : α) := (A x ∩ A y).card
def load (A : α → Bucket) (s : Finset α) (x : α) := ∑ y ∈ s, shared A x y
def energy (A : α → Bucket) (s : Finset α) := ∑ x ∈ s, load A s x

variable {A : α → Bucket} {s Γ : Finset α} {x : α} {m : ℕ}

theorem shared_comm (A : α → Bucket) (x y : α) : shared A x y = shared A y x := by
  rw [shared,shared,inter_comm]

theorem energy_insert (hx : x ∉ s) (h : (A x).card = 178315) :
    energy A (insert x s) = 178315+2*load A s x+energy A s := by
  unfold energy load
  rw [sum_insert hx,sum_insert hx]
  have hs : shared A x x = 178315 := by simp [shared,h]
  simp_rw [sum_insert hx]
  rw [sum_add_distrib,hs]
  have hsym : ∑ y ∈ s, shared A y x = ∑ y ∈ s, shared A x y :=
    sum_congr rfl fun y _ => shared_comm A y x
  rw [hsym]
  ring

theorem energy_lower (h : ∀ i ∈ s, (A i).card = 178315) :
    s.card*(s.card*121293) ≤ energy A s := by
  let f (i : α) (j : Fin 262144) := if j ∈ A i then (1:ℕ) else 0
  let g (j : Fin 262144) := ∑ i ∈ s, f i j
  have ha : ∑ j, g j = s.card*178315 := by
    unfold g
    rw [sum_comm]
    have he (i) (hi : i ∈ s) : ∑ j, f i j = 178315 := by simp [f,h i hi]
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
  have hb : ∑ j, g j ^ 2 = energy A s := by
    simp only [sq,g,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    have he (j) : f l j * f i j = if j ∈ A i ∩ A l then 1 else 0 := by
      by_cases hj : j ∈ A i <;> simp [f,hj]
    rw [sum_congr rfl (fun j _ => he j),sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]
    rfl
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 262144 => (1:ℕ)) g
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,ha,hb] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℕ)<262144 by decide)
  nlinarith only [hc,sq_nonneg s.card]

/-- At minimum energy no exchange reduces the overlap. -/
theorem balanced_family (A : α → Bucket) (h : ∀ i ∈ Γ, (A i).card = 178315)
    (hs : m+1 ≤ Γ.card) :
    ∃ s ⊆ Γ, s.card = m+1 ∧ ∀ z ∈ Γ, z ∉ s →
      s.card*121293 ≤ (if 50 ≤ m then 58163 else 83829) + load A s z := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (energy A) (powersetCard_nonempty.mpr hs)
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  refine ⟨s,hsub,hc,fun z hz hzs => ?_⟩
  have hle (i) (hi : i ∈ s) : load A s i + shared A z i ≤ 178315 + load A s z := by
    have hn : z ∉ s.erase i := fun e => hzs (mem_of_mem_erase e)
    have h₀ := hmin (insert z (s.erase i)) (mem_powersetCard.mpr
      ⟨insert_subset hz ((erase_subset i s).trans hsub),by
        rw [card_insert_of_notMem hn,card_erase_of_mem hi,hc]; omega⟩)
    have h₁ := energy_insert (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
    rw [insert_erase hi] at h₁
    rw [h₁,energy_insert hn (h z hz)] at h₀
    have e (x) : load A (s.erase i) x + shared A x i = load A s x :=
      sum_erase_add _ _ hi
    have e' : shared A i i = 178315 := by simp [shared,h i (hsub hi)]
    have := e i
    have := e z
    omega
  have he := energy_lower (s:=s) (A:=A) fun i hi => h i (hsub hi)
  have ht := sum_le_card_nsmul s _ _ hle
  rw [sum_add_distrib,smul_eq_mul] at ht
  change energy A s + load A s z ≤ _ at ht
  split
  · rename_i hsize
    have hb := (Nat.add_le_add_right he (load A s z)).trans ht
    rw [hc] at hb ⊢
    by_contra! hsmall
    have hm := Nat.mul_le_mul_left m hsmall.le
    nlinarith only [hm,hb,hsize]
  have hshare (i) (hi : i ∈ s) : 94486 ≤ shared A z i := by
    unfold shared
    have he := Finset.card_union_add_card_inter (A z) (A i)
    have hd := Finset.card_le_univ (A z ∪ A i)
    rw [Fintype.card_fin] at hd
    rw [h z hz,h i (hsub hi)] at he
    omega
  have ht' := he.trans (sum_le_card_nsmul s _ (83829 + load A s z)
    (fun i hi => by have := hle i hi; have := hshare i hi; omega))
  rw [smul_eq_mul] at ht'
  exact le_of_mul_le_mul_left ht' (by omega)

def cardPoly (v : α → F) (s : Finset α) (i : α) : U :=
  ∏ j ∈ s.erase i, (Y-MvPolynomial.C (v j))

theorem cardPoly_mem (v : α → F) (s : Finset α) :
    (∏ j ∈ s, (Y-MvPolynomial.C (v j))) ∈ Submodule.span F (powers L s.card) := by
  induction s using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨0,by simp,by simp⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    let V := Submodule.span F (powers L (t.card+1))
    have step {p : U} (hp : p ∈ Submodule.span F (powers L t.card)) :
        (Y-MvPolynomial.C (v i))*p ∈ V := by
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨j,hj,rfl⟩ := hp
        rw [sub_mul,←pow_succ',←MvPolynomial.smul_eq_C_mul]
        exact V.sub_mem (Submodule.subset_span ⟨j+1,by omega,rfl⟩)
          (V.smul_mem _ (Submodule.subset_span ⟨j,by omega,rfl⟩))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact V.smul_mem a hx
    exact step ih

theorem cards_span {v : α → F} (hv : Set.InjOn v s) (hc : s.card = m+1) :
    Submodule.span F (s.image (cardPoly v s) : Set U) = Submodule.span F (powers L m) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    simpa [cardPoly,card_erase_of_mem hi,hc] using cardPoly_mem v (s.erase i)
  rintro p ⟨i,hi,rfl⟩
  have hd : (X^i : Polynomial F).degree < (s.card : WithBot ℕ) := by
    rw [degree_X_pow,hc]
    exact_mod_cast (show i<m+1 by omega)
  let φ : Polynomial F →ₐ[F] U := Polynomial.aeval Y
  have hv' : (Y:U)^i = φ (X^i) := by simp [φ]
  rw [hv',Lagrange.eq_interpolate hv hd,Lagrange.interpolate_apply,map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_mul,Lagrange.basis,map_prod]
  simp only [Lagrange.basisDivisor,map_mul,map_sub,prod_mul_distrib]
  rw [←mul_assoc]
  simp only [φ,Polynomial.aeval_C,Polynomial.aeval_X,MvPolynomial.algebraMap_eq]
  rw [←map_prod,←map_mul,←MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem (cardPoly v s) hj))

variable {k : ℕ}

theorem clear_common {D W : L[X]} (hd : D ≠ 0) (hw : W ≠ 0) (h : D.natDegree = 178315)
    (hh : (m+1)*121293 ≤ (if 50 ≤ m then 58163 else 83829) + W.natDegree) :
    ∃ g : L[X], ∀ p : L[X], W ∣ D*p → p.natDegree ≤ m*k →
      ∃ q, p = g*q ∧ q.natDegree ≤ (k-121293)*m + (if 50 ≤ m then 115185 else 140851) := by
  let c := GCDMonoid.gcd W D
  obtain ⟨g,hg⟩ : c ∣ W := gcd_dvd_left W D
  have hn : c ≠ 0 := left_ne_zero_of_mul (hg ▸ hw)
  have hn' : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hw)
  have hcg : W.natDegree = c.natDegree + g.natDegree := by rw [hg,natDegree_mul hn hn']
  have hc : c.natDegree ≤ 178315 := (natDegree_le_of_dvd (gcd_dvd_right W D) hd).trans h.le
  refine ⟨g,fun p hp he => ?_⟩
  have hq : W ∣ c*p := dvd_gcd_mul_iff_dvd_mul.mpr hp
  rw [hg] at hq
  obtain ⟨q,hq⟩ := (mul_dvd_mul_iff_left hn).mp hq
  refine ⟨q,hq,?_⟩
  by_cases hq' : q=0
  · simp [hq']
  rw [hq,natDegree_mul hn' hq'] at he
  have hr : m*k ≤ (k-121293)*m + 121293*m := by
    rw [←add_mul,mul_comm m]
    exact Nat.mul_le_mul_right m (by omega)
  split_ifs at * <;> omega

theorem jet_card (v : α → L[X]) (i : α) (s : Finset α) (f : L[X]) (z : F) :
    jet f z (cardPoly (fun i => ι (v i)) s i) = ι (∏ j ∈ s.erase i, (f-v j)) := by
  simp [jet,cardPoly]

theorem point_factor (v : α → L[X]) {i : α} (hi : i ∈ s) (z : F) :
    ∃ g : L[X], ∀ j ∈ s, ∃ q : L[X],
      jet (v i) z (cardPoly (fun i => ι (v i)) s j) = ι (g*q) ∧ q.natDegree ≤ 0 := by
  refine ⟨∏ l ∈ s.erase i, (v i-v l),fun j hj => ?_⟩
  rw [jet_card]
  by_cases h : i = j
  · subst j
    exact ⟨1,by simp⟩
  refine ⟨0,?_,by simp⟩
  rw [prod_eq_zero (mem_erase.mpr ⟨h,hi⟩) (sub_self _),mul_zero]

variable {v : α → L[X]} {node word : Fin 262144 → L}

theorem shared_factor (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k)
    (hs : s ⊆ Γ) (hc : s.card = m+1) {i : α} (hi : i ∈ Γ)
    (hu : s.card*121293 ≤ (if 50 ≤ m then 58163 else 83829) + load A s i) (z : F) :
    ∃ g : L[X], ∀ j ∈ s, ∃ q : L[X],
      jet (v i) z (cardPoly (fun i => ι (v i)) s j) = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*m+(if 50 ≤ m then 115185 else 140851) := by
  let D := subVanishPoly node (A i)
  let f (j : α) := subVanishPoly node (A i ∩ A j)
  let W := ∏ j ∈ s, f j
  have hf (j : α) (_ : j ∈ s) : f j ≠ 0 := subVanishPoly_ne_zero _ _
  have dw : W.natDegree = load A s i := by
    unfold W
    rw [natDegree_prod s f hf]
    simp only [f,subVanishPoly_natDegree,load,shared]
  have dd : D.natDegree = 178315 := by simp only [D,subVanishPoly_natDegree,hA i hi]
  obtain ⟨g,hg⟩ := clear_common (k:=k) (m:=m) (show D ≠ 0 from subVanishPoly_ne_zero _ _)
    (show W ≠ 0 from prod_ne_zero_iff.mpr hf) dd (by rwa [dw,←hc])
  have hd (j) (hj : j ∈ s) : f j ∣ v i - v j := by
    refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl => ?_
    rw [Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
  refine ⟨g,fun j hj => ?_⟩
  have hvg : f j ∣ D := by
    unfold f D subVanishPoly
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
  have hw : W ∣ D * ∏ l ∈ s.erase j, (v i - v l) := by
    unfold W
    rw [←mul_prod_erase s f hj]
    exact mul_dvd_mul hvg (prod_dvd_prod_of_dvd _ _ fun l hl => hd l (mem_of_mem_erase hl))
  have hl : (∏ l ∈ s.erase j, (v i - v l)).natDegree ≤ m*k := by
    apply (natDegree_prod_le _ _).trans
    have hu := sum_le_card_nsmul (s.erase j) (fun l => (v i-v l).natDegree) k
      (fun l hl => natDegree_sub_le _ _ |>.trans
        (max_le (hk i hi) (hk l (hs (mem_of_mem_erase hl)))))
    rwa [card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at hu
  obtain ⟨q,hq,hq'⟩ := hg _ hw hl
  exact ⟨q,by rw [jet_card,hq],hq'⟩

/-- Each basis element omits one of the selected polynomials. On an outside
label all products share the overlap factors, up to one copy of its locator.
At a selected label only one of the products can be nonzero. -/
theorem balanced_powers (m : ℕ) (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) = Submodule.span F (powers L m)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*m+(if 50 ≤ m then 115185 else 140851) := by
  have ht := IsFractionRing.injective L[X] F
  by_cases h : m+1 ≤ Γ.card
  · obtain ⟨s,hs,hc,hgood⟩ := balanced_family A hA h
    have hin : Set.InjOn (fun i => ι (v i)) s :=
      fun i hi j hj hij => hv (hs hi) (hs hj) (ht hij)
    refine ⟨_,cards_span hin hc,fun i hi z => ?_⟩
    by_cases hi' : i ∈ s
    · obtain ⟨g,hg⟩ := point_factor v hi' z
      refine ⟨g,fun p hp => ?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      obtain ⟨q,hq,hl⟩ := hg j hj
      exact ⟨q,hq,le_trans hl (Nat.zero_le _)⟩
    obtain ⟨g,hg⟩ := shared_factor hn hA he hk hs hc hi (hgood i hi hi') z
    refine ⟨g,fun p hp => ?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hg j hj
  obtain ⟨s,hs,hc⟩ := Infinite.exists_superset_card_eq (Γ.image v) (m+1)
    (card_image_le.trans (by omega))
  have hin : Set.InjOn (fun x : L[X] => ι x) s := ht.injOn
  refine ⟨_,cards_span hin hc,fun i hi z => ?_⟩
  obtain ⟨g,hg⟩ := point_factor (fun x : L[X] => x) (hs (mem_image_of_mem v hi)) z
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq,hl⟩ := hg j hj
  exact ⟨q,hq,le_trans hl (Nat.zero_le _)⟩

theorem balanced_unary {d t u w : ℕ} (htd : t ≤ d)
    (hn : Function.Injective node) (hA : ∀ i ∈ Γ, 178315 ≤ (A i).card)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*(d-t)+(if 50 ≤ d-t then 115185 else 140851)+k*t := by
  choose! A' hs hc using fun i hi => exists_subset_card_eq (hA i hi)
  obtain ⟨B,hB,huse⟩ := balanced_powers (d-t) hn hc
    (fun i hi j hj => he i hi j (hs i hi hj)) hv hk
  refine ⟨_,product_span (u:=u) (w:=w) htd hB,fun i hi z => ?_⟩
  obtain ⟨g,hg⟩ := huse i hi z
  refine ⟨g,fun p hp => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
  obtain ⟨q,hq,h₀⟩ := hg a ha
  obtain ⟨r,hr,h₁⟩ := tail_jet _ hb _ (hk i hi) z
  refine ⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
  rw [map_mul,hq,hr,←map_mul,mul_assoc]

end Koala7014.ShiftedBasis.RevisedCompression
end
end UnitRevisedOverlapBasis

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.RevisedCompression
open Polynomial Finset
open scoped Polynomial Classical
variable {L α : Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)

section LiftTail
variable {Γ : Finset α} {v : α → L[X]} {k : ℕ}
private theorem binary_tail_spec {t u w : ℕ} {p : U} :
    p ∈ tailset L t u w ↔ ∃ a b c : ℕ, a+b+c ≤ t ∧ b+2*c ≤ w ∧ c ≤ u ∧
      p = Y^a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  constructor
  · intro hp
    obtain ⟨⟨i,a,b,c⟩,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi,hd,hw,hc⟩ := mem_shiftedIndex.mp hi
    change i ≤ t-t at hi
    have : i = 0 := by omega
    subst i
    exact ⟨a,b,c,hd,hw,hc,by simp [shiftedGen]⟩
  rintro ⟨a,b,c,hd,hw,hc,rfl⟩
  exact Finset.mem_image.mpr ⟨(0,a,b,c),mem_shiftedIndex.mpr
    ⟨Nat.zero_le _,hd,hw,hc⟩,by simp [shiftedGen]⟩

private theorem binary_tail_split {t u w : ℕ} {p : U} :
    p ∈ tailset L t u w ↔ ∃ r ∈ Finset.range (w+1),
      ∃ q ∈ tailset L (t-u) 0 r, ∃ h ∈ tailset L (min t u) u (w-r), q*h = p := by
  constructor
  · intro hp
    obtain ⟨a,b,c,hd,hw,hc,rfl⟩ := binary_tail_spec.mp hp
    let j := min b (t-u)
    let i := min a (t-u-j)
    have hj : j ≤ b := min_le_left _ _
    have hi : i ≤ a := min_le_left _ _
    have hs : i+j ≤ t-u := by unfold i j; omega
    have hr : (a-i)+(b-j)+c ≤ min t u := by unfold i j; omega
    refine ⟨j,Finset.mem_range.mpr (by omega),
      _,binary_tail_spec.mpr ⟨i,j,0,by omega,by omega,le_rfl,rfl⟩,
      _,binary_tail_spec.mpr ⟨a-i,b-j,c,hr,by omega,hc,rfl⟩,?_⟩
    conv_rhs => rw [←Nat.add_sub_of_le hi,←Nat.add_sub_of_le hj]
    simp only [pow_add,pow_zero]
    ring
  rintro ⟨r,hr,q,hq,h,hh,rfl⟩
  obtain ⟨a,b,c,hd,hw,hc,rfl⟩ := binary_tail_spec.mp hq
  obtain ⟨e,f,g,hD,hW,hg,rfl⟩ := binary_tail_spec.mp hh
  have := Finset.mem_range.mp hr
  exact binary_tail_spec.mpr ⟨a+e,b+f,c+g,by omega,by omega,by omega,by
    simp only [pow_add]; ring⟩

theorem lift_binary {t u w R : ℕ} {B : ℕ → Finset U}
    (hB : ∀ r : ℕ, Submodule.span F (B r : Set U) =
      Submodule.span F (tailset L (t-u) 0 r : Set U))
    (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k)
    (huse : ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ r : ℕ, ∀ p ∈ B r, ∃ q : L[X],
      jet (v i) z p = ι (g*q) ∧ q.natDegree ≤ R) :
    ∃ E : Finset U, Submodule.span F (E : Set U) =
      Submodule.span F (tailset L t u w : Set U) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ E, ∃ q : L[X],
        jet (v i) z p = ι (g*q) ∧ q.natDegree ≤ R + k*min t u := by
  let E := (Finset.range (w+1)).biUnion fun r =>
    Finset.image₂ (· * ·) (B r) (tailset L (min t u) u (w-r))
  refine ⟨E,?_,?_⟩
  · apply le_antisymm <;> apply Submodule.span_le.mpr
    · intro p hp
      obtain ⟨r,hr,hm⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q,hq,h,hh,rfl⟩ := Finset.mem_image₂.mp hm
      have hq' : q ∈ Submodule.span F (tailset L (t-u) 0 r : Set U) := by
        rw [←hB r]
        exact Submodule.subset_span hq
      refine span_mul _ _ ?_ _ hq'
      exact fun z hz => Submodule.subset_span
        (binary_tail_split.mpr ⟨r,hr,z,hz,h,hh,rfl⟩)
    intro p hp
    obtain ⟨r,hr,q,hq,h,hh,rfl⟩ := binary_tail_split.mp hp
    have hq' : q ∈ Submodule.span F (B r : Set U) := by
      rw [hB r]
      exact Submodule.subset_span hq
    refine span_mul _ _ ?_ _ hq'
    exact fun z hz => Submodule.subset_span (Finset.mem_biUnion.mpr
      ⟨r,hr,Finset.mem_image₂.mpr ⟨z,hz,h,hh,rfl⟩⟩)
  intro i hi z
  obtain ⟨g,hg⟩ := huse i hi z
  refine ⟨g,?_⟩
  intro p hp
  obtain ⟨r,_,hm⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,h,hh,rfl⟩ := Finset.mem_image₂.mp hm
  obtain ⟨a,ha,hd⟩ := hg r q hq
  obtain ⟨b,hb,hD⟩ := tail_jet _ hh _ (hk i hi) z
  refine ⟨a*b,?_,natDegree_mul_le.trans (Nat.add_le_add hd hD)⟩
  rw [map_mul,ha,hb,←map_mul,mul_assoc]

end LiftTail

section TwoRows
local notation "Z" => (MvPolynomial.X (1:Fin 4) : Poly4 L)
variable {β : Type*} {P v : β → L[X]} {m r k : ℕ}
variable {s B T : Finset β} {i j : β}

def overlapVal (p a f : L[X]) (b : Bool) : L[X] :=
  if b then p * (f-a).derivative - p.derivative*(f-a) else p*(f-a)

def overlapRow (p a : L[X]) (b : Bool) : U :=
  if b then MvPolynomial.C (ι p)*(Z-MvPolynomial.C (ι a.derivative)) -
    MvPolynomial.C (ι p.derivative)*(Y-MvPolynomial.C (ι a))
  else MvPolynomial.C (ι p)*(Y-MvPolynomial.C (ι a))

def rowProd (P v : β → L[X]) (B T : Finset β) : U :=
  ∏ j ∈ B, overlapRow (P j) (v j) (decide (j ∈ T))

def valProd (P v : β → L[X]) (B T : Finset β) (f : L[X]) : L[X] :=
  ∏ j ∈ B, overlapVal (P j) (v j) f (decide (j ∈ T))

theorem jet_overlapRow (p a f : L[X]) (z : F) (b : Bool) :
    jet f z (overlapRow p a b) = ι (overlapVal p a f b) := by
  cases b <;> simp [jet,overlapRow,overlapVal]

theorem jet_rowProd (P v : β → L[X]) (B T : Finset β) (f : L[X]) (z : F) :
    jet f z (rowProd P v B T) = ι (valProd P v B T f) := by
  simp only [rowProd,valProd,map_prod,jet_overlapRow]

theorem overlap_dvd {p a f D : L[X]} (hp : D ∣ p) (hf : D ∣ f-a) (b : Bool) :
    D^2 ∣ overlapVal p a f b := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,hq⟩ := hf
  cases b
  · exact ⟨p*q, by simp [overlapVal,hq];ring⟩
  exact ⟨p*q.derivative-p.derivative*q, by simp [overlapVal,hq,derivative_mul];ring⟩

theorem overlap_height {p a f : L[X]} (hp : p.natDegree ≤ 178315)
    (ha : a.natDegree ≤ k) (hf : f.natDegree ≤ k) (b : Bool) :
    (overlapVal p a f b).natDegree ≤ k+178315 := by
  have h := (natDegree_sub_le f a).trans (max_le hf ha)
  have hh := natDegree_derivative_le (f-a)
  have hh' := natDegree_derivative_le p
  unfold overlapVal
  split
  · exact (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  exact natDegree_mul_le.trans (by omega)

theorem overlap_self (p a : L[X]) (b : Bool) : overlapVal p a a b = 0 := by
  simp [overlapVal]

theorem valProd_self (P v : β → L[X]) (B T : Finset β) {a : β} (ha : a ∈ B) :
    valProd P v B T (v a) = 0 := prod_eq_zero ha (overlap_self _ _ _)

theorem valProd_edge (P v : β → L[X]) (B T : Finset β) (f : L[X])
    {j : β} (hj : j ∈ B) (hj' : j ∈ T) :
    overlapVal (P j) (v j) f false * valProd P v B T f =
      overlapVal (P j) (v j) f true * valProd P v B (T.erase j) f := by
  have h : (∏ a ∈ B.erase j, overlapVal (P a) (v a) f (decide (a ∈ T))) =
      ∏ a ∈ B.erase j, overlapVal (P a) (v a) f (decide (a ∈ T.erase j)) := by
    apply prod_congr rfl
    intro a ha
    simp [(mem_erase.mp ha).1]
  unfold valProd
  rw [← mul_prod_erase _ _ hj, ← mul_prod_erase B
    (fun a => overlapVal (P a) (v a) f (decide (a ∈ T.erase j))) hj, h]
  simp [hj',mul_left_comm]

theorem overlap_nonzero (hp : ∀ j ∈ s, P j ≠ 0) (hv : Set.InjOn v (s : Set β))
    (hi : i ∈ s) (hj : j ∈ s.erase i) :
    overlapVal (P j) (v j) (v i) false ≠ 0 := by
  exact mul_ne_zero (hp j (mem_of_mem_erase hj))
    (sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hv (mem_of_mem_erase hj) hi h.symm)))

theorem rowProd_insert_left (P v : β → L[X]) (hj : j ∉ B) (ht : T ⊆ B) :
    rowProd P v (insert j B) T = overlapRow (P j) (v j) false * rowProd P v B T := by
  have hn : j ∉ T := fun h => hj (ht h)
  simp [rowProd,prod_insert hj,hn]

theorem rowProd_insert_right (P v : β → L[X]) (hj : j ∉ B) (ht : j ∉ T) :
    rowProd P v (insert j B) (insert j T) =
      overlapRow (P j) (v j) true * rowProd P v B T := by
  unfold rowProd
  rw [prod_insert hj]
  simp only [mem_insert,eq_self_iff_true,true_or,decide_true]
  congr 1
  refine prod_congr rfl ?_
  intro a ha
  simp [show a ≠ j from fun e => hj (e ▸ ha)]

def firstBox (L : Type*) [Field L] (m r : ℕ) :=
  Submodule.span (BaseField L) (tailset L m 0 r : Set (Poly4 L))

theorem first_monomial {a b : ℕ} (hd : a+b ≤ m) (hr : b ≤ r) :
    (Y:U)^a * Z^b ∈ firstBox L m r := by
  exact Submodule.subset_span (Finset.mem_coe.mpr (binary_tail_spec.mpr
    ⟨a,b,0,by omega,by omega,le_rfl,by simp⟩))

theorem first_iff {p : U} :
    p ∈ tailset L m 0 r ↔ ∃ a b : ℕ, a+b ≤ m ∧ b ≤ r ∧ p = Y^a * Z^b := by
  rw [binary_tail_spec]
  constructor
  · rintro ⟨a,b,c,hd,hr,hc,rfl⟩
    have h : c=0 := by omega
    exact ⟨a,b,by omega,by omega,by simp [h]⟩
  rintro ⟨a,b,hd,hr,rfl⟩
  exact ⟨a,b,0,by omega,by omega,le_rfl,by simp⟩

theorem first_mul {a f : L[X]} {p : U} (hp : p ∈ firstBox L m r)
    (b : Bool) {t : ℕ} (hr : r ≤ t) (hr' : b = true → r+1 ≤ t) :
    p * overlapRow a f b ∈ firstBox L (m+1) t := by
  refine span_mul (firstBox L (m+1) t) _ ?_ p hp
  intro q hq
  obtain ⟨i,j,hd,hj,rfl⟩ := first_iff.mp hq
  let V := firstBox L (m+1) t
  have h₀ : (Y:U)^i * Z^j ∈ V := first_monomial (by omega) (by omega)
  have h₁ : (Y:U)^i * Z^j * Y ∈ V := by
    rw [mul_right_comm,← pow_succ]
    exact first_monomial (by omega) (by omega)
  have aux (c : F) (x : U) (hx : x ∈ V) : MvPolynomial.C c * x ∈ V := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact V.smul_mem _ hx
  have hY : (Y:U)^i * Z^j * (Y-MvPolynomial.C (ι f)) ∈ V := by
    rw [mul_sub,mul_comm _ (MvPolynomial.C _)]
    exact V.sub_mem h₁ (aux _ _ h₀)
  cases b
  · simp only [overlapRow,Bool.false_eq_true,ite_false]
    rw [mul_left_comm]
    exact aux _ _ hY
  have h₂ : (Y:U)^i * Z^j * Z ∈ V := by
    rw [mul_assoc,←pow_succ]
    exact first_monomial (by omega) (by have := hr' rfl; omega)
  have hZ : (Y:U)^i * Z^j * (Z-MvPolynomial.C (ι f.derivative)) ∈ V := by
    rw [mul_sub,mul_comm _ (MvPolynomial.C _)]
    exact V.sub_mem h₂ (aux _ _ h₀)
  simp only [overlapRow,ite_true,mul_sub (Y^i * Z^j)]
  rw [mul_left_comm (Y^i * Z^j) (MvPolynomial.C (ι a)),
      mul_left_comm (Y^i * Z^j) (MvPolynomial.C (ι a.derivative))]
  exact V.sub_mem (aux _ _ hZ) (aux _ _ hY)

theorem rowProd_mem (P v : β → L[X]) (ht : T ⊆ B) (hr : T.card ≤ r) :
    rowProd P v B T ∈ firstBox L B.card r := by
  induction B using Finset.induction_on generalizing T r with
  | empty =>
    simpa [rowProd] using first_monomial (L:=L) (m:=0) (r:=r) (a:=0) (b:=0)
      (by omega) (by omega)
  | @insert j B hj ih =>
    rw [card_insert_of_notMem hj]
    by_cases h : j ∈ T
    · have ht' : T.erase j ⊆ B := by
        intro a ha
        exact (mem_insert.mp (ht (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
      have hp := ih ht' (le_refl _)
      rw [← insert_erase h, rowProd_insert_right P v hj (notMem_erase j T),mul_comm]
      rw [←insert_erase h,card_insert_of_notMem (notMem_erase j T)] at hr
      exact first_mul hp true (by omega) (fun _ => hr)
    have ht' : T ⊆ B := by
      intro a ha
      exact (mem_insert.mp (ht ha)).resolve_left (by rintro rfl; contradiction)
    rw [rowProd_insert_left P v hj ht',mul_comm]
    exact first_mul (ih ht' hr) false le_rfl (by simp)

theorem row_cancel (M : Submodule F U) {x : U} {a : L[X]} (ha : a ≠ 0)
    (h : MvPolynomial.C (ι a) * x ∈ M) : x ∈ M := by
  have hz : ι a ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr ha
  rw [← MvPolynomial.smul_eq_C_mul] at h
  simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using M.smul_mem (ι a)⁻¹ h

theorem row_scale (M : Submodule F U) {x : U} (hx : x ∈ M) (a : L[X]) :
    MvPolynomial.C (ι a) * x ∈ M := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact M.smul_mem _ hx

theorem row_linear (M : Submodule F U) {p : U} {a b c d : L[X]}
    (ha : a ≠ 0) (hc : c ≠ 0) (hbd : b ≠ d)
    (hi : p * overlapRow a b false ∈ M) (hj : p * overlapRow c d false ∈ M) :
    p ∈ M ∧ p*Y ∈ M ∧ (p * overlapRow a b true ∈ M → p*Z ∈ M) := by
  have u : p*Y-MvPolynomial.C (ι b)*p ∈ M := by
    apply row_cancel M ha
    convert hi using 1
    simp only [overlapRow,Bool.false_eq_true,ite_false]
    ring
  have v : p*Y-MvPolynomial.C (ι d)*p ∈ M := by
    apply row_cancel M hc
    convert hj using 1
    simp only [overlapRow,Bool.false_eq_true,ite_false]
    ring
  have h : p ∈ M := by
    apply row_cancel M (sub_ne_zero.mpr hbd)
    rw [map_sub,map_sub,sub_mul]
    convert M.sub_mem v u using 1
    abel
  have hy : p*Y ∈ M := by
    simpa only [sub_add_cancel] using M.add_mem u (row_scale M h b)
  refine ⟨h,hy,fun hz => ?_⟩
  apply row_cancel M ha
  convert M.add_mem (M.add_mem hz (row_scale M u a.derivative))
    (row_scale M (row_scale M h b.derivative) a) using 1
  simp only [overlapRow,ite_true]
  ring

theorem row_generate (M : Submodule F U) (hv : Set.InjOn v (s : Set β))
    (hp : ∀ j ∈ s, P j ≠ 0) (hs : s.card = m+1)
    {p : U}
    (h : ∀ B ⊆ s, B.card = m → ∀ T ⊆ B, T.card ≤ r → p * rowProd P v B T ∈ M)
    {a b : ℕ} (hd : a+b ≤ m) (hb : b ≤ r) :
    p * (Y^a * Z^b) ∈ M := by
  induction m generalizing s p a b r with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    simpa [ha,hb,rowProd] using h ∅ (empty_subset _) rfl ∅ (empty_subset _) (by simp)
  | succ m ih =>
    have hh {j : β} (hj : j ∈ s) {a' b' : ℕ} (hd' : a'+b' ≤ m) (hb' : b' ≤ r) :
        p * (Y^a' * Z^b') * overlapRow (P j) (v j) false ∈ M := by
      rw [mul_right_comm]
      refine ih (s:=s.erase j) (hv.mono (erase_subset j s)) (fun q hq => hp q (mem_of_mem_erase hq))
        (by rw [card_erase_of_mem hj,hs]; omega) ?_ hd' hb'
      intro B hB hcard T hT hTcard
      have hjB : j ∉ B := fun u => notMem_erase j s (hB u)
      have hsub := insert_subset hj (hB.trans (erase_subset j s))
      have z := h _ hsub (by rw [card_insert_of_notMem hjB,hcard]) T
        (hT.trans (subset_insert ..)) hTcard
      rwa [rowProd_insert_left P v hjB hT,←mul_assoc] at z
    have hz {j : β} (hj : j ∈ s) {a' b' : ℕ} (hd' : a'+b' ≤ m) (hb' : b'+1 ≤ r) :
        p * (Y^a' * Z^b') * overlapRow (P j) (v j) true ∈ M := by
      rw [mul_right_comm]
      refine ih (s:=s.erase j) (r:=r-1) (hv.mono (erase_subset j s))
        (fun q hq => hp q (mem_of_mem_erase hq))
        (by rw [card_erase_of_mem hj,hs]; omega) ?_ hd' (by omega)
      intro B hB hcard T hT hTcard
      have hjB : j ∉ B := fun u => notMem_erase j s (hB u)
      have hjT : j ∉ T := fun u => hjB (hT u)
      have hsub := insert_subset hj (hB.trans (erase_subset j s))
      have z := h _ hsub (by rw [card_insert_of_notMem hjB,hcard]) _ (insert_subset_insert j hT)
        (by rw [card_insert_of_notMem hjT]; omega)
      rwa [rowProd_insert_right P v hjB hjT,←mul_assoc] at z
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨j,hj,hij⟩ := exists_mem_ne (show 1 < s.card by omega) i
    have hne : v i ≠ v j := fun e => hij (hv hi hj e).symm
    have combine {a' b' : ℕ} (hd' : a'+b' ≤ m) (hb' : b' ≤ r) :=
      row_linear M (hp i hi) (hp j hj) hne (hh hi hd' hb') (hh hj hd' hb')
    cases b with
    | succ b =>
      rw [pow_succ,←mul_assoc (Y^a : U),←mul_assoc]
      exact (combine (show a+b ≤ m by omega) (by omega)).2.2 (hz hi (by omega) hb)
    | zero =>
      cases a with
      | zero => exact (combine (show 0+0 ≤ m by omega) hb).1
      | succ a =>
        rw [pow_succ,mul_right_comm (Y^a : U),←mul_assoc]
        exact (combine (show a+0 ≤ m by omega) hb).2.1


local notation "S₂" => (MvPolynomial.X (2:Fin 4) : Poly4 L)

def pairRow (p a : L[X]) : U :=
  (Y-MvPolynomial.C (ι a)) *
    (MvPolynomial.C (ι (p^2)) * (S₂-MvPolynomial.C (ι (hasseDeriv 2 a))) -
     MvPolynomial.C (ι (p*p.derivative)) * (Z-MvPolynomial.C (ι a.derivative)) +
     MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p)) * (Y-MvPolynomial.C (ι a)))

def pairProd (P v : β → L[X]) (s A : Finset β) (i j : β) (T T' : Finset β) : U :=
  (∏ l ∈ A, pairRow (P l) (v l)) *
    rowProd P v ((s \ A).erase i) T * rowProd P v ((s \ A).erase j) T'

def pairBox (L : Type*) [Field L] (m : ℕ) :=
  Submodule.span (BaseField L) (tailset L (2*m) m (2*m) : Set (Poly4 L))

/-- In the pair row the coefficient of the second derivative is the
first value row up to a scalar. The remaining terms use no second jet. -/
theorem pair_reshape (M : Submodule F U) (r f : L[X]) {p : U}
    (h₀ : p ∈ M) (h₁ : p * Y ∈ M) (h₂ : p * Z ∈ M)
    (h₃ : p * Y * Y ∈ M) (h₄ : p * Y * Z ∈ M) :
    p * pairRow r f ∈ M ↔
      MvPolynomial.C (ι (r^2)) * (p * S₂ * (Y - MvPolynomial.C (ι f))) ∈ M := by
  let q := p * (Y - MvPolynomial.C (ι f))
  have hq : q ∈ M := by
    unfold q
    rw [mul_sub,mul_comm p (MvPolynomial.C _)]
    exact M.sub_mem h₁ (row_scale M h₀ f)
  have hr : q * (Y - MvPolynomial.C (ι f)) ∈ M := by
    have hy : q * Y ∈ M := by
      unfold q
      rw [mul_right_comm,mul_sub,mul_comm _ (MvPolynomial.C _)]
      exact M.sub_mem h₃ (row_scale M h₁ f)
    rw [mul_sub,mul_comm q (MvPolynomial.C _)]
    exact M.sub_mem hy (row_scale M hq f)
  have ht : q * (Z - MvPolynomial.C (ι f.derivative)) ∈ M := by
    have hz : q * Z ∈ M := by
      unfold q
      rw [mul_right_comm,mul_sub,mul_comm _ (MvPolynomial.C _)]
      exact M.sub_mem (by rwa [mul_right_comm]) (row_scale M h₂ f)
    rw [mul_sub,mul_comm q (MvPolynomial.C _)]
    exact M.sub_mem hz (row_scale M hq f.derivative)
  have eq : p * pairRow r f =
      MvPolynomial.C (ι (r^2)) * (p * S₂ * (Y - MvPolynomial.C (ι f))) +
      (MvPolynomial.C (ι (r.derivative^2-r*hasseDeriv 2 r)) *
         (q * (Y - MvPolynomial.C (ι f))) -
        MvPolynomial.C (ι (r*r.derivative)) * (q * (Z - MvPolynomial.C (ι f.derivative))) -
        MvPolynomial.C (ι (r^2)) * (MvPolynomial.C (ι (hasseDeriv 2 f)) * q)) := by
    unfold pairRow q
    ring
  rw [eq]
  exact M.add_mem_iff_left (M.sub_mem (M.sub_mem (row_scale _ hr _) (row_scale _ ht _))
      (row_scale _ (row_scale _ hq _) _))

def pairMono (L : Type*) [Field L] (a b c : ℕ) : Poly4 L :=
  MvPolynomial.X (0:Fin 4)^a * MvPolynomial.X (1:Fin 4)^b * MvPolynomial.X (2:Fin 4)^c

theorem pairMono_y (a b c : ℕ) : pairMono L a b c * Y = pairMono L (a+1) b c := by
  unfold pairMono
  rw [pow_succ]; ring

theorem pairMono_z (a b c : ℕ) : pairMono L a b c * Z = pairMono L a (b+1) c := by
  unfold pairMono
  rw [pow_succ]; ring

theorem pairMono_s (a b c : ℕ) : pairMono L a b c * S₂ = pairMono L a b (c+1) := by
  unfold pairMono
  rw [pow_succ,mul_assoc]

theorem pairMono_mem {a b c : ℕ} (ha : a+b+c ≤ 2*m) (hb : b+2*c ≤ 2*m)
    (hc : c ≤ m) : pairMono L a b c ∈ pairBox L m :=
  Submodule.subset_span (mem_coe.mpr (binary_tail_spec.mpr ⟨a,b,c,ha,hb,hc,rfl⟩))

theorem pairRow_mul (d f : L[X]) {p : U} (h : p ∈ pairBox L m) :
    p * pairRow d f ∈ pairBox L (m+1) := by
  refine span_mul _ _ ?_ _ h
  intro x hx
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := binary_tail_spec.mp hx
  change pairMono L a b c * pairRow d f ∈ pairBox L (m+1)
  have gen {u v e : ℕ} (ha : u+v+e ≤ 2*(m+1)) (hb : v+2*e ≤ 2*(m+1))
      (he : e ≤ m+1) := pairMono_mem (L:=L) ha hb he
  apply (pair_reshape (pairBox L (m+1)) d f (p:=pairMono L a b c) (gen (by omega) (by omega) (by omega))
    (by rw [pairMono_y]; exact gen (by omega) (by omega) (by omega))
    (by rw [pairMono_z]; exact gen (by omega) (by omega) (by omega))
    (by rw [pairMono_y,pairMono_y]; exact gen (by omega) (by omega) (by omega))
    (by rw [pairMono_y,pairMono_z]; exact gen (by omega) (by omega) (by omega))).mpr
  apply row_scale
  rw [mul_sub,mul_comm _ (MvPolynomial.C _),pairMono_s,pairMono_y]
  exact (pairBox _ _).sub_mem (gen (by omega) (by omega) (by omega))
    (row_scale _ (gen (by omega) (by omega) (by omega)) _)

theorem pair_empty_factor (P v : β → L[X]) (hs : s.card = m+1) (hi : i ∈ s)
    (T : Finset β) : rowProd P v (s.erase i) T ∈ firstBox L m m := by
  have e : (s.erase i).card = m := by rw [card_erase_of_mem hi,hs]; omega
  have eq : rowProd P v (s.erase i) T = rowProd P v (s.erase i) (T ∩ s.erase i) := by
    apply prod_congr rfl
    intro j hj
    simp [hj]
  rw [eq]
  have h := rowProd_mem P v (show T ∩ s.erase i ⊆ s.erase i from inter_subset_right)
    (card_le_card inter_subset_right)
  rwa [e] at h

theorem pair_empty_mul {p q : U} (hp : p ∈ firstBox L m m) (hq : q ∈ firstBox L m m) :
    p*q ∈ pairBox L m := by
  refine span_mul _ _ ?_ _ hp
  intro x hx
  obtain ⟨a,b,hd,_,rfl⟩ := first_iff.mp hx
  rw [mul_comm]
  refine span_mul _ _ ?_ _ hq
  intro y hy
  obtain ⟨a',b',hd',_,rfl⟩ := first_iff.mp hy
  rw [mul_mul_mul_comm,←pow_add,←pow_add]
  simpa only [pairMono,pow_zero,mul_one] using
    pairMono_mem (L:=L) (a:=a'+a) (b:=b'+b) (c:=0) (m:=m) (by omega) (by omega) (by omega)

theorem pair_sdiff (s A : Finset β) (i : β) :
    s \ insert i A = (s.erase i) \ A := by
  ext j
  simp only [mem_sdiff,mem_insert,mem_erase]
  tauto

theorem pair_insert (P v : β → L[X]) {A : Finset β} {l : β} (hl : l ∉ A)
    (i j : β) (T T' : Finset β) :
    pairProd P v s (insert l A) i j T T' =
      pairRow (P l) (v l) * pairProd P v (s.erase l) A i j T T' := by
  simp only [pairProd,prod_insert hl,pair_sdiff,mul_assoc]
theorem pairProd_mem (P v : β → L[X]) (hs : s.card = m+1) {A : Finset β}
    (ha : A ⊆ s) (hi : i ∈ s \ A) (hj : j ∈ s \ A) (T T' : Finset β) :
    pairProd P v s A i j T T' ∈ pairBox L m := by
  induction A using Finset.induction_on generalizing s m with
  | empty =>
    rw [sdiff_empty] at hi hj
    simpa [pairProd] using pair_empty_mul (pair_empty_factor P v hs hi T)
      (pair_empty_factor P v hs hj T')
  | @insert l A hl ih =>
    obtain ⟨hl',ha⟩ := insert_subset_iff.mp ha
    rw [pair_sdiff] at hi hj
    have hsub : A ⊆ s.erase l := fun j hj =>
      mem_erase.mpr ⟨fun e => hl (e ▸ hj),ha hj⟩
    have he : (s.erase l).card = m := by rw [card_erase_of_mem hl',hs]; omega
    have hm := card_pos.mpr (show (s.erase l).Nonempty from ⟨i,(mem_sdiff.mp hi).1⟩)
    cases m with
    | zero => omega
    | succ m =>
      rw [pair_insert P v hl,mul_comm]
      exact pairRow_mul _ _ (ih he hsub hi hj)

theorem row_generate_erase (M : Submodule F U) (hv : Set.InjOn v (s : Set β))
    (hp : ∀ j ∈ s, P j ≠ 0) (hs : s.card = m+1)
    {p : U} (h : ∀ i ∈ s, ∀ T : Finset β, p * rowProd P v (s.erase i) T ∈ M)
    {a b : ℕ} (hd : a+b ≤ m) : p * (Y^a * Z^b) ∈ M := by
  refine row_generate M hv hp hs (r:=b) ?_ hd le_rfl
  intro B hB hc T ht hr
  have he : ∃ i ∈ s, i ∉ B := by
    by_contra! hn
    have hsub : s ⊆ B := fun i hi => hn i hi
    have := card_le_card hsub
    omega
  obtain ⟨i,hi,hn⟩ := he
  have eq : B = s.erase i := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem hi,hs,hc]; omega)
    exact fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),hB hj⟩
  subst B
  exact h i hi T

theorem pair_generate_zero (M : Submodule F U) (hv : Set.InjOn v (s : Set β))
    (hp : ∀ j ∈ s, P j ≠ 0) (hs : s.card = m+1)
    {p : U}
    (h : ∀ A ⊆ s, ∀ i ∈ s \ A, ∀ j ∈ s \ A, ∀ T T' : Finset β, p * pairProd P v s A i j T T' ∈ M)
    {a b : ℕ} (hd : a+b ≤ 2*m) :
    p * pairMono L a b 0 ∈ M := by
  let i := min a m
  let j := min b (m-i)
  have hi : i ≤ a := min_le_left _ _
  have hj : j ≤ b := min_le_left _ _
  have h₁ : i+j ≤ m := by unfold j i; omega
  have h₂ : a-i + (b-j) ≤ m := by unfold j i; omega
  have eq : pairMono L a b 0 = (Y^i * Z^j) * (Y^(a-i) * Z^(b-j)) := by
    unfold pairMono
    rw [pow_zero,mul_one,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
  rw [eq,←mul_assoc]
  refine row_generate_erase M hv hp hs ?_ h₂
  intro l hl T
  rw [mul_right_comm]
  refine row_generate_erase M hv hp hs ?_ h₁
  intro k hk T'
  simpa only [pairProd,prod_empty,one_mul,sdiff_empty,mul_assoc] using
    h ∅ (empty_subset _) l (by simpa using hl) k (by simpa using hk) T T'

theorem pair_generate_mono (M : Submodule F U) (hv : Set.InjOn v (s : Set β))
    (hp : ∀ j ∈ s, P j ≠ 0) (hs : s.card = m+1)
    {p : U}
    (h : ∀ A ⊆ s, ∀ i ∈ s \ A, ∀ j ∈ s \ A, ∀ T T' : Finset β, p * pairProd P v s A i j T T' ∈ M)
    {a b c : ℕ} (ha : a+b+c ≤ 2*m) (hb : b+2*c ≤ 2*m) (hc : c ≤ m) :
    p * pairMono L a b c ∈ M := by
  induction c generalizing s p a b m with
  | zero => exact pair_generate_zero M hv hp hs h (by omega)
  | succ c ih =>
    cases m with
    | zero => omega
    | succ m =>
      let u := a-1
      let q := p * pairMono L u b c
      have hu : u + b + c ≤ 2*m := by unfold u; omega
      have h₀ : q ∈ M := ih hv hp hs h (by omega) (by omega) (by omega)
      have h₁ : q * Y ∈ M := by
        unfold q
        rw [mul_assoc p,pairMono_y]
        exact ih hv hp hs h (by omega) (by omega) (by omega)
      have h₂ : q * Z ∈ M := by
        unfold q
        rw [mul_assoc p,pairMono_z]
        exact ih hv hp hs h (by omega) (by omega) (by omega)
      have h₃ : q * Y * Y ∈ M := by
        unfold q
        rw [mul_assoc p,pairMono_y,mul_assoc,pairMono_y]
        exact ih hv hp hs h (by omega) (by omega) (by omega)
      have h₄ : q * Y * Z ∈ M := by
        unfold q
        rw [mul_assoc p,pairMono_y,mul_assoc,pairMono_z]
        exact ih hv hp hs h (by omega) (by omega) (by omega)
      have part {l : β} (hl : l ∈ s) : q * S₂ * overlapRow 1 (v l) false ∈ M := by
        simp only [overlapRow,Bool.false_eq_true,ite_false,map_one,one_mul]
        apply row_cancel M (pow_ne_zero 2 (hp _ hl))
        apply (pair_reshape M (P l) (v l) h₀ h₁ h₂ h₃ h₄).mp
        unfold q
        rw [mul_right_comm]
        refine ih (s:=s.erase l) (hv.mono (erase_subset l s))
          (fun i hi => hp i (mem_of_mem_erase hi))
          (by rw [card_erase_of_mem hl,hs]; omega) ?_ hu (by omega) (by omega)
        intro A ha' i hi j hj T T'
        have hn : l ∉ A := fun t => notMem_erase l s (ha' t)
        have he := h (insert l A) (insert_subset hl (ha'.trans (erase_subset l s)))
          i (by rwa [pair_sdiff]) j (by rwa [pair_sdiff]) T T'
        rwa [pair_insert P v hn,←mul_assoc] at he
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
      obtain ⟨j,hj,hij⟩ := exists_mem_ne (show 1 < s.card by omega) i
      have hne : v i ≠ v j := fun e => hij (hv hi hj e).symm
      have hr := row_linear M one_ne_zero one_ne_zero hne (part hi) (part hj)
      by_cases hpos : a = 0
      · have he : u = a := by unfold u;omega
        have hz := hr.1
        unfold q at hz
        rwa [mul_assoc p,pairMono_s,he] at hz
      have he : u+1 = a := by unfold u;omega
      have hz := hr.2.1
      unfold q at hz
      rwa [mul_assoc p,pairMono_s,mul_assoc,pairMono_y,he] at hz

theorem pair_generate (M : Submodule F U)
    (hv : Set.InjOn v (s : Set β)) (hp : ∀ j ∈ s, P j ≠ 0)
    (hs : s.card = m+1)
    (h : ∀ A ⊆ s, ∀ i ∈ s \ A, ∀ j ∈ s \ A, ∀ T T' : Finset β, pairProd P v s A i j T T' ∈ M) :
    (tailset L (2*m) m (2*m) : Set U) ⊆ M := by
  intro p hp'
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := binary_tail_spec.mp hp'
  have g := pair_generate_mono M hv hp hs (p:=1)
    (fun A hA i hi j hj T T' => by simpa only [one_mul] using h A hA i hi j hj T T') ha hb hc
  rw [one_mul] at g
  exact g
def pairedVal (p a f : L[X]) : L[X] :=
  (f-a) * (p^2*hasseDeriv 2 (f-a) - (p*p.derivative)*(f-a).derivative +
    (p.derivative^2-p*hasseDeriv 2 p)*(f-a))

theorem pairRow_jet (p a f : L[X]) (z : F) :
    jet f z (pairRow p a) = ι (pairedVal p a f) := by
  simp [jet,pairRow,pairedVal]

theorem pairedVal_self (p a : L[X]) : pairedVal p a a = 0 := by
  simp [pairedVal]

theorem pairedVal_dvd {p a f D : L[X]} (hp : D ∣ p) (hf : D ∣ f-a) :
    D^4 ∣ pairedVal p a f := by
  have hm (b c : L[X]) : hasseDeriv 2 (b*c) =
      b*hasseDeriv 2 c + b.derivative*c.derivative + hasseDeriv 2 b*c := by
    rw [hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,
      hasseDeriv_zero,hasseDeriv_one,LinearMap.id_apply]
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨u,hu⟩ := hf
  refine ⟨u * (p^2*hasseDeriv 2 u - p*p.derivative*u.derivative +
    (p.derivative^2-p*hasseDeriv 2 p)*u),?_⟩
  simp only [pairedVal,hu,hm,derivative_mul]
  ring

theorem pairedVal_height {p a f : L[X]} (hp : p.natDegree ≤ 178315)
    (ha : a.natDegree ≤ k) (hf : f.natDegree ≤ k) :
    (pairedVal p a f).natDegree ≤ 2*(k+178315) := by
  have h₀ := (natDegree_sub_le f a).trans (max_le hf ha)
  have h₁ := natDegree_derivative_le (f-a)
  have h₂ := natDegree_hasseDeriv_le (f-a) 2
  have g₁ := natDegree_derivative_le p
  have g₂ := natDegree_hasseDeriv_le p 2
  have h₃ : (p^2).natDegree ≤ 356630 := by rw [natDegree_pow]; omega
  have g₃ : (p.derivative^2).natDegree ≤ 356630 := by rw [natDegree_pow]; omega
  have g₄ : (p*p.derivative).natDegree ≤ 356630 := natDegree_mul_le.trans (by omega)
  have g₅ : (p.derivative^2-p*hasseDeriv 2 p).natDegree ≤ 356630 :=
    (natDegree_sub_le ..).trans (max_le g₃ (natDegree_mul_le.trans (by omega)))
  refine natDegree_mul_le.trans ?_
  have h₄ : (p^2*hasseDeriv 2 (f-a) - (p*p.derivative)*(f-a).derivative +
      (p.derivative^2-p*hasseDeriv 2 p)*(f-a)).natDegree ≤ 356630+k := by
    refine (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
    all_goals exact natDegree_mul_le.trans (by omega)
  omega

def pairValue (P v : β → L[X]) (s A : Finset β) (i j : β) (T T' : Finset β) (f : L[X]) : L[X] :=
  (∏ l ∈ A, pairedVal (P l) (v l) f) *
    valProd P v ((s \ A).erase i) T f * valProd P v ((s \ A).erase j) T' f

theorem pairProd_jet (P v : β → L[X]) (s A : Finset β) (i j : β) (T T' : Finset β)
    (f : L[X]) (z : F) :
    jet f z (pairProd P v s A i j T T') = ι (pairValue P v s A i j T T' f) := by
  simp only [pairProd,pairValue,map_prod,map_mul,pairRow_jet,jet_rowProd]

theorem pairValue_zero {A : Finset β} {a : β} (ha : a ∈ s) (hne : a ≠ i ∨ a ≠ j)
    (P v : β → L[X]) (T T' : Finset β) :
    pairValue P v s A i j T T' (v a) = 0 := by
  unfold pairValue
  by_cases h : a ∈ A
  · rw [prod_eq_zero h (pairedVal_self _ _),zero_mul,zero_mul]
  have hu := mem_sdiff.mpr ⟨ha,h⟩
  rcases hne with hi|hj
  · rw [valProd_self _ _ _ _ (mem_erase.mpr ⟨hi,hu⟩),mul_zero,zero_mul]
  rw [valProd_self _ _ _ _ (mem_erase.mpr ⟨hj,hu⟩),mul_zero]

theorem pairValue_dvd {A : Finset β} {f D : L[X]} {b : β → L[X]}
    (ha : A ⊆ s) (hi : i ∈ s \ A) (hj : j ∈ s \ A)
    (h₀ : ∀ l ∈ s, b l ∣ D) (h₁ : ∀ l ∈ s, b l ∣ P l)
    (h₂ : ∀ l ∈ s, b l ∣ f-v l) (T T' : Finset β) :
    (∏ l ∈ s, b l)^4 ∣ D^4*pairValue P v s A i j T T' f := by
  have hs {l : β} (hl : l ∈ s \ A) := (mem_sdiff.mp hl).1
  have hc {a : β} (h : a ∈ s \ A) (R : Finset β) :
      (∏ l ∈ s \ A, b l)^2 ∣ D^2*valProd P v ((s \ A).erase a) R f := by
    unfold valProd
    rw [←mul_prod_erase _ b h,mul_pow,←Finset.prod_pow]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (h₀ a (hs h)) 2)
      (prod_dvd_prod_of_dvd _ _ fun l hl => overlap_dvd (h₁ l (hs (mem_of_mem_erase hl)))
        (h₂ l (hs (mem_of_mem_erase hl))) _)
  have hd : (∏ l ∈ A, b l)^4 ∣ ∏ l ∈ A, pairedVal (P l) (v l) f := by
    rw [←Finset.prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun l hl => pairedVal_dvd (h₁ l (ha hl)) (h₂ l (ha hl))
  have h := mul_dvd_mul (mul_dvd_mul (hc hi T) (hc hj T')) hd
  refine dvd_trans ?_ (dvd_trans h ?_)
  · rw [←prod_sdiff ha,mul_pow,show (4:ℕ)=2+2 from rfl,pow_add]
  unfold pairValue
  exact dvd_of_eq (by ring)

theorem pairValue_height {A : Finset β} {f : L[X]} (ha : A ⊆ s)
    (hi : i ∈ s \ A) (hj : j ∈ s \ A) (hc : s.card = m+1)
    (hp : ∀ l ∈ s, (P l).natDegree ≤ 178315) (hv : ∀ l ∈ s, (v l).natDegree ≤ k)
    (hf : f.natDegree ≤ k) (T T' : Finset β) :
    (pairValue P v s A i j T T' f).natDegree ≤ 2*m*(k+178315) := by
  have hs {l : β} (hl : l ∈ s \ A) := (mem_sdiff.mp hl).1
  have he {a : β} (hu : a ∈ s \ A) (R : Finset β) :
      (valProd P v ((s \ A).erase a) R f).natDegree ≤ (m-A.card)*(k+178315) := by
    unfold valProd
    apply (natDegree_prod_le _ _).trans
    have h := sum_le_card_nsmul ((s \ A).erase a)
      (fun l => (overlapVal (P l) (v l) f (decide (l ∈ R))).natDegree)
      (k+178315) (fun l hl => overlap_height (hp l (hs (mem_of_mem_erase hl)))
        (hv l (hs (mem_of_mem_erase hl))) hf _)
    rwa [card_erase_of_mem hu,card_sdiff_of_subset ha,hc,
      show m+1-A.card-1=m-A.card by omega,smul_eq_mul] at h
  have hd : (∏ l ∈ A, pairedVal (P l) (v l) f).natDegree ≤ A.card*(2*(k+178315)) := by
    apply (natDegree_prod_le _ _).trans
    simpa only [smul_eq_mul] using sum_le_card_nsmul A
      (fun l => (pairedVal (P l) (v l) f).natDegree)
      (2*(k+178315)) (fun l hl => pairedVal_height (hp l (ha hl)) (hv l (ha hl)) hf)
  have hu : 0 < (s \ A).card := card_pos.mpr ⟨i,hi⟩
  rw [card_sdiff_of_subset ha,hc] at hu
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add hd (he hi T))) (he hj T')).trans ?_)
  have heq : A.card + (m-A.card) = m := by omega
  nlinarith only [congrArg (fun n => n*(k+178315)) heq]


/-- The first and third coefficients obtained after clearing denominators in h/P. -/
def plainRow (a : L[X]) : U := Y - MvPolynomial.C (ι a)

def cubicRow (p a : L[X]) : U :=
  MvPolynomial.C (ι (p^2)) * (S₂-MvPolynomial.C (ι (hasseDeriv 2 a))) -
    MvPolynomial.C (ι (p*p.derivative)) * (Z-MvPolynomial.C (ι a.derivative)) +
    MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p)) * (Y-MvPolynomial.C (ι a))

theorem cubicRow_iff (M : Submodule F U) (p a : L[X]) {q : U}
    (h₀ : q ∈ M) (h₁ : q*Y ∈ M) (h₂ : q*Z ∈ M) :
    q * cubicRow p a ∈ M ↔ MvPolynomial.C (ι (p^2)) * (q*S₂) ∈ M := by
  have hy : q * (Y - MvPolynomial.C (ι a)) ∈ M := by
    rw [mul_sub,mul_comm q (MvPolynomial.C _)]
    exact M.sub_mem h₁ (row_scale M h₀ _)
  have hz : q * (Z - MvPolynomial.C (ι a.derivative)) ∈ M := by
    rw [mul_sub,mul_comm q (MvPolynomial.C _)]
    exact M.sub_mem h₂ (row_scale M h₀ _)
  have he : q*cubicRow p a =
      MvPolynomial.C (ι (p^2)) * (q*S₂) +
      (MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p)) *
         (q * (Y - MvPolynomial.C (ι a))) -
        MvPolynomial.C (ι (p*p.derivative)) * (q * (Z - MvPolynomial.C (ι a.derivative))) -
        MvPolynomial.C (ι (p^2)) * (MvPolynomial.C (ι (hasseDeriv 2 a)) * q)) := by
    unfold cubicRow
    ring
  rw [he]
  exact M.add_mem_iff_left (M.sub_mem (M.sub_mem (row_scale _ hy _) (row_scale _ hz _))
      (row_scale _ (row_scale _ h₀ _) _))

theorem overlapRow_mem (M : Submodule F U) (p a : L[X]) {q : U}
    (h₀ : q ∈ M) (h₁ : q*Y ∈ M) (h₂ : q*Z ∈ M) (b : Bool) :
    q * overlapRow p a b ∈ M := by
  have hy : q * (Y - MvPolynomial.C (ι a)) ∈ M := by
    rw [mul_sub,mul_comm q (MvPolynomial.C _)]
    exact M.sub_mem h₁ (row_scale M h₀ _)
  have hz : q * (Z - MvPolynomial.C (ι a.derivative)) ∈ M := by
    rw [mul_sub,mul_comm q (MvPolynomial.C _)]
    exact M.sub_mem h₂ (row_scale M h₀ _)
  cases b
  · convert row_scale M hy p using 1
    simp only [overlapRow,Bool.false_eq_true,ite_false]
    ring
  convert M.sub_mem (row_scale M hz p) (row_scale M hy p.derivative) using 1
  simp only [overlapRow,ite_true]
  ring


/-- A product at one centre is generated by its value representative and
products meeting a second centre. All scalar operations here are in the span. -/
theorem cross_swap (M : Submodule F U) {q : U} {p a r b : L[X]}
    (hp : p ≠ 0) (hr : r ≠ 0) (hab : a ≠ b)
    (h₀ : q * overlapRow p a false * overlapRow p a false ∈ M)
    (h₂ : ∀ u v : Bool, q * overlapRow p a u * overlapRow r b v ∈ M)
    (h₃ : q * plainRow a * cubicRow r b ∈ M) :
    (∀ u v : Bool, q * overlapRow p a u * overlapRow p a v ∈ M) ∧ q * pairRow p a ∈ M := by
  have aux {u : Bool} (h : q * overlapRow p a u * overlapRow p a false ∈ M) :=
    row_linear M hr hp hab.symm (h₂ u false) h
  obtain ⟨ht,hY,hZ⟩ := aux h₀
  have hd (u : Bool) : q * overlapRow p a u * overlapRow p a false ∈ M := by
    rw [mul_right_comm]
    exact overlapRow_mem M _ _ ht hY (hZ (h₂ false true)) u
  constructor
  · intro u v
    obtain ⟨hx,hy,hz⟩ := aux (hd u)
    exact overlapRow_mem M _ _ hx hy (hz (h₂ u true)) v
  let t := q * plainRow a
  have eq : MvPolynomial.C (ι p) * t = q * overlapRow p a false := by
    simp only [t,plainRow,overlapRow,Bool.false_eq_true,ite_false]
    ring
  have h₄ : t ∈ M := row_cancel M hp (eq.symm ▸ ht)
  have h₅ : t*Y ∈ M := row_cancel M hp (by rw [←mul_assoc,eq]; exact hY)
  have h₆ : t*Z ∈ M := row_cancel M hp (by rw [←mul_assoc,eq]; exact hZ (h₂ false true))
  have h₇ := row_cancel M (pow_ne_zero 2 hr) ((cubicRow_iff M r b h₄ h₅ h₆).mp h₃)
  change q * (plainRow a * cubicRow p a) ∈ M
  rw [←mul_assoc]
  exact (cubicRow_iff M p a h₄ h₅ h₆).mpr (row_scale M h₇ _)

theorem cross_overlap_one (p a : L[X]) (b : Bool) :
    overlapRow p a b ∈ firstBox L 1 1 := by
  have h := overlapRow_mem (firstBox L 1 1) p a (q:=1)
    (by simpa using (first_monomial (L:=L) (m:=1) (r:=1) (a:=0) (b:=0) (by decide) (by decide)))
    (by simpa using (first_monomial (L:=L) (m:=1) (r:=1) (a:=1) (b:=0) (by decide) (by decide)))
    (by simpa using (first_monomial (L:=L) (m:=1) (r:=1) (a:=0) (b:=1) (by decide) (by decide))) b
  rwa [one_mul] at h


theorem cross_cubic_one (a r b : L[X]) : plainRow a * cubicRow r b ∈ pairBox L 1 := by
  have gen {i j k : ℕ} (h : i+j+k ≤ 2) (h' : j+2*k ≤ 2) :
      pairMono L i j k ∈ pairBox L 1 :=
    pairMono_mem h h' (by omega)
  have hm {i j k : ℕ} (h : i+j+k ≤ 1) (h' : j+2*k ≤ 2) :
      plainRow a * pairMono L i j k ∈ pairBox L 1 := by
    rw [plainRow,sub_mul,mul_comm (Y:U),pairMono_y]
    exact (pairBox L 1).sub_mem (gen (by omega) h') (row_scale _ (gen (by omega) h') _)
  apply (cubicRow_iff _ _ _
    (by simpa [pairMono] using hm (i:=0) (j:=0) (k:=0) (by decide) (by decide))
    (by simpa [pairMono] using hm (i:=1) (j:=0) (k:=0) (by decide) (by decide))
    (by simpa [pairMono] using hm (i:=0) (j:=1) (k:=0) (by decide) (by decide))).mpr
  apply row_scale
  simpa [pairMono] using hm (i:=0) (j:=0) (k:=1) (by decide) (by decide)

theorem cross_mul {p q : U} (hp : p ∈ pairBox L m) (hq : q ∈ pairBox L 1) :
    p*q ∈ pairBox L (m+1) := by
  refine span_mul _ _ ?_ _ hp
  intro x hx
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := binary_tail_spec.mp hx
  rw [mul_comm]
  refine span_mul _ _ ?_ _ hq
  intro y hy
  obtain ⟨e,f,g,he,hf,hg,rfl⟩ := binary_tail_spec.mp hy
  refine Submodule.subset_span (binary_tail_spec.mpr
    ⟨e+a,f+b,g+c,by omega,by omega,by omega,by simp only [pow_add]; ring⟩)



theorem cubic_dvd {D p a f : L[X]} (hp : D ∣ p) (hf : D ∣ f-a) :
    D^3 ∣ p^2*hasseDeriv 2 (f-a) - p*p.derivative*(f-a).derivative +
      (p.derivative^2-p*hasseDeriv 2 p)*(f-a) := by
  have hm (b c : L[X]) : hasseDeriv 2 (b*c) =
      b*hasseDeriv 2 c + b.derivative*c.derivative + hasseDeriv 2 b*c := by
    rw [hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,
      hasseDeriv_zero,hasseDeriv_one,LinearMap.id_apply]
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨u,hu⟩ := hf
  refine ⟨p^2*hasseDeriv 2 u - p*p.derivative*u.derivative +
    (p.derivative^2-p*hasseDeriv 2 p)*u,?_⟩
  simp only [hu,hm,derivative_mul]
  ring

/-- Multiplicity one at the first centre and three at the second, or two at each. -/
def crossRow (p a r b : L[X]) : Option (Bool × Bool) → U
  | none => plainRow a * cubicRow r b
  | some (u,v) => overlapRow p a u * overlapRow r b v

def crossVal (p a r b f : L[X]) : Option (Bool × Bool) → L[X]
  | none => (f-a) * (r^2*hasseDeriv 2 (f-b) - r*r.derivative*(f-b).derivative +
    (r.derivative^2-r*hasseDeriv 2 r)*(f-b))
  | some (u,v) => overlapVal p a f u * overlapVal r b f v

theorem crossRow_jet (p a r b f : L[X]) (z : F) (t : Option (Bool × Bool)) :
    jet f z (crossRow p a r b t) = ι (crossVal p a r b f t) := by
  rcases t with _|⟨u,v⟩
  · simp [jet,crossRow,crossVal,cubicRow,plainRow]
  simp only [crossRow,crossVal,map_mul,jet_overlapRow]

theorem crossRow_box (p a r b : L[X]) (t : Option (Bool × Bool)) :
    crossRow p a r b t ∈ pairBox L 1 := by
  rcases t with _|⟨u,v⟩
  · exact cross_cubic_one a r b
  exact pair_empty_mul (cross_overlap_one _ _ _) (cross_overlap_one _ _ _)

theorem crossVal_left (p a r b : L[X]) (t : Option (Bool × Bool)) :
    crossVal p a r b a t = 0 := by
  rcases t with _|⟨u,v⟩ <;> simp [crossVal,overlap_self]

theorem crossVal_right (p a r b : L[X]) (t : Option (Bool × Bool)) :
    crossVal p a r b b t = 0 := by
  rcases t with _|⟨u,v⟩ <;> simp [crossVal,overlap_self]


theorem crossVal_height {p a r b f : L[X]}
    (hp : p.natDegree ≤ 178315) (ha : a.natDegree ≤ k)
    (hr : r.natDegree ≤ 178315) (hb : b.natDegree ≤ k) (hf : f.natDegree ≤ k)
    (t : Option (Bool × Bool)) :
    (crossVal p a r b f t).natDegree ≤ 2*(k+178315) := by
  rcases t with _|⟨u,v⟩
  · have h₀ := (natDegree_sub_le f b).trans (max_le hf hb)
    have h₁ := natDegree_derivative_le (f-b)
    have h₂ := natDegree_hasseDeriv_le (f-b) 2
    have g₁ := natDegree_derivative_le r
    have g₂ := natDegree_hasseDeriv_le r 2
    have h₃ : (r^2).natDegree ≤ 356630 := by rw [natDegree_pow]; omega
    have g₃ : (r.derivative^2).natDegree ≤ 356630 := by rw [natDegree_pow]; omega
    have g₄ : (r*r.derivative).natDegree ≤ 356630 := natDegree_mul_le.trans (by omega)
    have g₅ : (r.derivative^2-r*hasseDeriv 2 r).natDegree ≤ 356630 :=
      (natDegree_sub_le ..).trans (max_le g₃ (natDegree_mul_le.trans (by omega)))
    have h₄ : (r^2*hasseDeriv 2 (f-b) - r*r.derivative*(f-b).derivative +
        (r.derivative^2-r*hasseDeriv 2 r)*(f-b)).natDegree ≤ 356630+k := by
      refine (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
      all_goals exact natDegree_mul_le.trans (by omega)
    rw [crossVal]
    have h₅ := (natDegree_sub_le f a).trans (max_le hf ha)
    exact natDegree_mul_le.trans (by omega)
  rw [crossVal,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (overlap_height hp ha hf u) (overlap_height hr hb hf v))

theorem crossVal_four {D p a f : L[X]} (hp : D ∣ p) (ha : D ∣ f-a)
    (t : Option (Bool × Bool)) : D^4 ∣ crossVal p a p a f t := by
  rcases t with _|⟨u,v⟩
  · exact pairedVal_dvd hp ha
  rw [crossVal,show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_dvd_mul (overlap_dvd hp ha u) (overlap_dvd hp ha v)

theorem crossVal_dvd {B D V p a r b f : L[X]} (hp : B ∣ p) (ha : B ∣ f-a)
    (hr : V ∣ r) (hb : V ∣ f-b) (h₀ : B ∣ D) (h₁ : V ∣ D)
    (t : Option (Bool × Bool)) : (B*V)^4 ∣ D^4*crossVal p a r b f t := by
  rcases t with _|⟨u,v⟩
  · have he := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₀ 3) h₁)
      (mul_dvd_mul ha (cubic_dvd hr hb))
    rw [crossVal,show (B*V)^4 = (B^3*V)*(B*V^3) by ring,show D^4 = D^3*D by ring]
    exact he
  have he := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₀ 2) (pow_dvd_pow_of_dvd h₁ 2))
    (mul_dvd_mul (overlap_dvd hp ha u) (overlap_dvd hr hb v))
  rw [crossVal,show (B*V)^4 = (B^2*V^2)*(B^2*V^2) by ring,show D^4 = D^2*D^2 by ring]
  exact he


def pairedWord (P v : β → L[X]) (B : Finset β) (u : β → Option (Bool × Bool)) : U :=
  ∏ l ∈ B, crossRow (P l) (v l) (P l) (v l) (u l)

theorem pairedWord_box (P v : β → L[X]) (B : Finset β) (u : β → Option (Bool × Bool)) :
    pairedWord P v B u ∈ pairBox L B.card := by
  induction B using Finset.induction_on with
  | empty =>
    simpa [pairMono,pairedWord] using
      (pairMono_mem (L:=L) (m:=0) (a:=0) (b:=0) (c:=0) (by decide) (by decide) (by decide))
  | @insert l B hl ih =>
    rw [pairedWord,prod_insert hl,mul_comm,card_insert_of_notMem hl]
    exact cross_mul ih (crossRow_box _ _ _ _ _)

theorem pairedWord_eq (P v : β → L[X]) {A : Finset β} (ha : A ⊆ s) (hi : i ∈ s \ A)
    (T T' : Finset β) :
    pairProd P v s A i i T T' =
      pairedWord P v (s.erase i) (fun l =>
        if l ∈ A then none else some (decide (l ∈ T),decide (l ∈ T'))) := by
  have hsub : A ⊆ s.erase i := by
    intro l hl
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hi).2 hl,ha hl⟩
  have he : (s.erase i) \ A = (s \ A).erase i := by ext; simp [and_assoc]
  rw [pairedWord,←prod_sdiff hsub,he]
  unfold pairProd rowProd
  rw [mul_assoc,←Finset.prod_mul_distrib,mul_comm]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro l hl
    simp only [if_neg (mem_sdiff.mp (mem_of_mem_erase hl)).2,crossRow]
  intro l hl
  rw [if_pos hl]
  rfl

theorem pairedWord_zero (P v : β → L[X]) (B : Finset β) (u : β → Option (Bool × Bool))
    {a : β} (ha : a ∈ B) (z : F) : jet (v a) z (pairedWord P v B u) = 0 := by
  rw [pairedWord,map_prod]
  exact prod_eq_zero ha (by rw [crossRow_jet,crossVal_left,map_zero])

theorem pairedWord_eval {f : L[X]} {b : β → L[X]}
    (hp : ∀ j ∈ B, (P j).natDegree ≤ 178315) (hv : ∀ j ∈ B, (v j).natDegree ≤ k)
    (hf : f.natDegree ≤ k) (h₁ : ∀ l ∈ B, b l ∣ P l) (h₂ : ∀ l ∈ B, b l ∣ f-v l)
    (u : β → Option (Bool × Bool)) (z : F) :
    ∃ q : L[X], jet f z (pairedWord P v B u) = ι q ∧ (∏ l ∈ B, b l)^4 ∣ q ∧
      q.natDegree ≤ B.card*(2*(k+178315)) := by
  let c l := crossVal (P l) (v l) (P l) (v l) f (u l)
  refine ⟨∏ l ∈ B, c l,?_,?_,?_⟩
  · simp only [pairedWord,c,map_prod,crossRow_jet]
  · rw [←Finset.prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun l hl => crossVal_four (h₁ l hl) (h₂ l hl) _
  apply (natDegree_prod_le _ _).trans
  simpa only [smul_eq_mul] using sum_le_card_nsmul B (fun l => (c l).natDegree)
    (2*(k+178315)) (fun l hl => crossVal_height (hp l hl) (hv l hl) (hp l hl) (hv l hl) hf _)



section CrossSupport
variable {R : ℕ} {f g : L[X]} {v₀ g₀ : α → L[X]} {Γ : Finset α}

/-- A site is either a centre or comes with its locator and the full family of
common divisors. The latter are uniform over all admissible cross products. -/
def crossSite (P v : β → L[X]) (s : Finset β) (m R k : ℕ) (f g : L[X]) : Prop :=
  (∃ a ∈ s, f = v a ∧ g = pairValue P v s ∅ a a ∅ ∅ f) ∨
  ((∀ l ∈ s, (P l).natDegree ≤ 178315) ∧ (∀ l ∈ s, (v l).natDegree ≤ k) ∧
    f.natDegree ≤ k ∧ ∃ (D : L[X]) (b : β → L[X]),
      (∀ l ∈ s, b l ∣ D) ∧ (∀ l ∈ s, b l ∣ P l) ∧ (∀ l ∈ s, b l ∣ f-v l) ∧
      ∀ p : L[X], (∏ l ∈ s, b l)^4 ∣ D^4*p → p.natDegree ≤ 2*m*(k+178315) →
        ∃ q, p = g*q ∧ q.natDegree ≤ R)

theorem crossSite_ordinary (h : crossSite P v s m R k f g) (hs : s.card = m+1)
    {A : Finset β} (ha : A ⊆ s) (hi : i ∈ s \ A) (hj : j ∈ s \ A)
    (T T' : Finset β) (he : i ≠ j ∨ (A=∅ ∧ T=∅ ∧ T'=∅)) :
    ∃ q, pairValue P v s A i j T T' f = g*q ∧ q.natDegree ≤ R := by
  rcases h with ⟨a,ha',rfl,rfl⟩|⟨hp,hv,hf,D,b,h₀,h₁,h₂,hg⟩
  · by_cases e : a ≠ i ∨ a ≠ j
    · exact ⟨0,by rw [pairValue_zero ha' e,mul_zero]; simp⟩
    push Not at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,rfl,rfl⟩ := he.resolve_left (not_not.mpr rfl)
    exact ⟨1,by simp⟩
  exact hg _ (pairValue_dvd ha hi hj h₀ h₁ h₂ _ _)
    (pairValue_height ha hi hj hs hp hv hf _ _)


theorem crossSite_split (h : crossSite P v s m R k f g) (hs : s.card = m+1)
    (hi : i ∈ s) (hl : j ∈ s.erase i) (u : β → Option (Bool × Bool))
    (t : Option (Bool × Bool)) (z : F) :
    ∃ q : L[X], jet f z (pairedWord P v ((s.erase i).erase j) u *
      crossRow (P j) (v j) (P i) (v i) t) = ι (g*q) ∧ q.natDegree ≤ R := by
  rw [map_mul,crossRow_jet]
  rcases h with ⟨a,ha,rfl,rfl⟩|⟨hp,hv,hf,D,b,h₀,h₁,h₂,hg⟩
  · refine ⟨0,?_,by simp⟩
    by_cases h : a=i
    · subst a
      rw [crossVal_right,map_zero,mul_zero,mul_zero,map_zero]
    by_cases e : a=j
    · subst a
      rw [crossVal_left,map_zero,mul_zero,mul_zero,map_zero]
    rw [pairedWord_zero P v _ u (mem_erase.mpr ⟨e,mem_erase.mpr ⟨h,ha⟩⟩),
      zero_mul,mul_zero,map_zero]
  have hin := mem_of_mem_erase hl
  have he := (erase_subset j (s.erase i)).trans (erase_subset i s)
  obtain ⟨q,hq,hb,hd⟩ := pairedWord_eval
    (fun l hl => hp l (he hl)) (fun l hl => hv l (he hl)) hf
    (fun l hl => h₁ l (he hl)) (fun l hl => h₂ l (he hl)) u z
  let c := crossVal (P j) (v j) (P i) (v i) f t
  have hw : (∏ l ∈ s, b l)^4 ∣ D^4*(q*c) := by
    have h₃ := crossVal_dvd (h₁ j hin) (h₂ j hin) (h₁ i hi) (h₂ i hi) (h₀ j hin) (h₀ i hi) t
    have h₄ := mul_dvd_mul h₃ hb
    rw [←mul_prod_erase s b hi,←mul_prod_erase (s.erase i) b hl,
      ←mul_assoc,mul_comm (b i),mul_pow]
    convert h₄ using 1
    unfold c
    ring
  have hd' : (q*c).natDegree ≤ 2*m*(k+178315) := by
    have hh : 0 < (s.erase i).card := card_pos.mpr ⟨j,hl⟩
    have hc : c.natDegree ≤ 2*(k+178315) :=
      crossVal_height (hp j hin) (hv j hin) (hp i hi) (hv i hi) hf t
    have e : ((s.erase i).erase j).card+1=m := by
      rw [card_erase_of_mem hl]
      rw [card_erase_of_mem hi,hs] at hh ⊢
      omega
    refine natDegree_mul_le.trans ((Nat.add_le_add hd hc).trans ?_)
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,e]
    exact le_of_eq (by ring)
  obtain ⟨p,he',hl'⟩ := hg _ hw hd'
  refine ⟨p,?_,hl'⟩
  rw [hq,←map_mul,←he']


def crossFamily (v₀ g₀ : α → L[X]) (Γ : Finset α) (m b : ℕ) : Set U :=
  {p | p ∈ pairBox L m ∧ ∀ a ∈ Γ, ∀ z : F, ∃ q : L[X],
    jet (v₀ a) z p = ι (g₀ a*q) ∧ q.natDegree ≤ b}

theorem cross_span (hv : Set.InjOn v (s : Set β)) (hp : ∀ j ∈ s, P j ≠ 0)
    (hs : s.card = m+1)
    (hcov : ∀ a ∈ Γ, crossSite P v s m R k (v₀ a) (g₀ a)) :
    (tailset L (2*m) m (2*m) : Set U) ⊆
      Submodule.span F (crossFamily v₀ g₀ Γ m R) := by
  let M := Submodule.span F (crossFamily v₀ g₀ Γ m R)
  have hraw {A : Finset β} (ha : A ⊆ s) {i j : β} (hi : i ∈ s \ A) (hj : j ∈ s \ A)
      (T T' : Finset β) (he : i ≠ j ∨ (A=∅ ∧ T=∅ ∧ T'=∅)) :
      pairProd P v s A i j T T' ∈ M := by
    refine Submodule.subset_span ⟨pairProd_mem P v hs ha hi hj T T',?_⟩
    intro a ha' z
    obtain ⟨q,hq,hd⟩ := crossSite_ordinary (hcov a ha') hs ha hi hj T T' he
    exact ⟨q,by rw [pairProd_jet,hq],hd⟩
  refine pair_generate M hv hp hs ?_
  intro A ha i hi j hj T T'
  by_cases hn : i=j
  swap
  · exact hraw ha hi hj T T' (Or.inl hn)
  subst j
  rw [pairedWord_eq P v ha hi T T']
  have hi' := (mem_sdiff.mp hi).1
  have horig : pairedWord P v (s.erase i) (fun _ => some (false,false)) ∈ M := by
    have he : i ∈ s \ (∅ : Finset β) := by simpa using hi'
    have h := hraw (empty_subset _) he he ∅ ∅ (Or.inr ⟨rfl,rfl,rfl⟩)
    rw [pairedWord_eq P v (empty_subset _) he] at h
    simpa using h
  have hgen (X : Finset β) (hx : X ⊆ s.erase i) (u : β → Option (Bool × Bool))
      (hu : ∀ l ∈ s.erase i, l ∉ X → u l = some (false,false)) :
      pairedWord P v (s.erase i) u ∈ M := by
    induction X using Finset.induction_on generalizing u with
    | empty =>
      suffices h : pairedWord P v (s.erase i) u =
          pairedWord P v (s.erase i) (fun _ => some (false,false)) by rwa [h]
      exact prod_congr rfl fun l hl => by rw [hu l hl (notMem_empty _)]
    | @insert l X hl ih =>
      obtain ⟨hl',hx'⟩ := insert_subset_iff.mp hx
      let B := (s.erase i).erase l
      let q := pairedWord P v B u
      have hs' : B.card+1=m := by
        have hh := card_pos.mpr (show (s.erase i).Nonempty from ⟨l,hl'⟩)
        unfold B
        rw [card_erase_of_mem hl']
        rw [card_erase_of_mem hi',hs] at hh ⊢
        omega
      have hsplit (t : Option (Bool × Bool)) : q * crossRow (P l) (v l) (P i) (v i) t ∈ M := by
        refine Submodule.subset_span ⟨?_,fun a h z => crossSite_split (hcov a h) hs hi' hl' u t z⟩
        have hh := cross_mul (pairedWord_box P v B u) (crossRow_box (P l) (v l) (P i) (v i) t)
        rw [hs'] at hh
        exact hh

      let u' := fun j => if j=l then some (false,false) else u j
      have hb := ih hx' u' (by
        intro j hj hh
        unfold u'
        split
        · rfl
        next hn => exact hu _ hj (by simp [hn,hh]))
      have hEq : pairedWord P v B u' = q := by
        refine prod_congr rfl fun j hj => ?_
        have hn : j ≠ l := (mem_erase.mp hj).1
        simp [u',hn]
      have he (t : β → Option (Bool × Bool)) :
          pairedWord P v (s.erase i) t = pairedWord P v B t *
            crossRow (P l) (v l) (P l) (v l) (t l) := by
        rw [pairedWord,←mul_prod_erase _ _ hl',mul_comm]
        rfl
      rw [he,hEq,show u' l = some (false,false) by simp [u'],crossRow,←mul_assoc] at hb
      have hl'' := mem_of_mem_erase hl'
      have hne : v l ≠ v i := fun e => (mem_erase.mp hl').1 (hv hl'' hi' e)
      obtain ⟨h₂,h₃⟩ := cross_swap M (hp _ hl'') (hp _ hi') hne hb
        (fun c d => by simpa only [crossRow,mul_assoc] using hsplit (some (c,d)))
        (by simpa only [crossRow,mul_assoc] using hsplit none)
      rw [he]
      rcases u l with _|⟨a,b⟩
      · exact h₃
      rw [crossRow,←mul_assoc]
      exact h₂ a b
  exact hgen _ (Subset.refl _) _ (fun _ h h' => False.elim (h' h))

theorem cross_abstract (hv : Set.InjOn v (s : Set β)) (hp : ∀ j ∈ s, P j ≠ 0)
    (hs : s.card = m+1) (hcov : ∀ a ∈ Γ, ∃ g, crossSite P v s m R k (v₀ a) g) :
    ∃ E : Finset U, Submodule.span F (E : Set U) = pairBox L m ∧
      ∀ a ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ E, ∃ q : L[X],
        jet (v₀ a) z p = ι (g*q) ∧ q.natDegree ≤ R := by
  choose! g hg using hcov
  obtain ⟨E,hE,ht⟩ :=
    Submodule.subset_span_finite_of_subset_span (cross_span hv hp hs hg)
  refine ⟨E,le_antisymm (Submodule.span_le.mpr (fun _ h => (hE h).1))
        (Submodule.span_le.mpr ht),?_⟩
  exact fun a ha z => ⟨g a,fun p hp => (hE hp).2 a ha z⟩


end CrossSupport


variable {R : ℕ} {f g : L[X]}

def coveredRows (P v : β → L[X]) (s : Finset β) (R k : ℕ) (f g : L[X]) :=
  (∃ a ∈ s, f = v a ∧ g = valProd P v (s.erase a) ∅ f) ∨
  ((∀ a ∈ s, ∀ j ∈ s, ∀ b,
      (overlapVal (P j) (v j) (v a) b).natDegree ≤ k+178315) ∧
    ∀ a ∈ s, ∀ T : Finset β, ∃ q, valProd P v (s.erase a) T f = g*q ∧
        q.natDegree ≤ R)

theorem covered_centre (h : coveredRows P v s R k f g) (hi : i ∈ s) :
    ∃ q, valProd P v (s.erase i) ∅ f = g*q ∧ q.natDegree ≤ R + (k+178315) := by
  rcases h with ⟨a,ha,rfl,rfl⟩|⟨_,h⟩
  · by_cases hi' : a=i
    · subst i
      exact ⟨1,by simp⟩
    exact ⟨0, by rw [valProd_self P v _ _ (mem_erase.mpr ⟨hi',ha⟩),mul_zero]; simp⟩
  obtain ⟨q,hq,hd⟩ := h i hi ∅
  exact ⟨q,hq,by omega⟩

def rowEdge (P v : β → L[X]) (s T : Finset β) (i j : β) :=
  MvPolynomial.C (ι (overlapVal (P j) (v j) (v i) false)) * rowProd P v (s.erase i) T -
  MvPolynomial.C (ι (overlapVal (P j) (v j) (v i) true)) * rowProd P v (s.erase i) (T.erase j)

theorem covered_edge (h : coveredRows P v s R k f g) (hi : i ∈ s)
    (hj : j ∈ s.erase i) (ht : j ∈ T) (z : F) :
    ∃ q, jet f z (rowEdge P v s T i j) = ι (g*q) ∧ q.natDegree ≤ R + (k+178315) := by
  simp only [rowEdge,map_sub,map_mul,jet_rowProd]
  simp only [jet,MvPolynomial.aeval_C,
    Algebra.algebraMap_self,RingHom.id_apply]
  rcases h with ⟨a,ha,rfl,rfl⟩|⟨hb,h⟩
  · refine ⟨0,?_,by simp⟩
    by_cases hi' : a=i
    · subst i
      rw [← map_mul,← map_mul,valProd_edge P v _ _ _ hj ht,sub_self,map_zero,mul_zero]
    rw [valProd_self P v _ T (mem_erase.mpr ⟨hi',ha⟩),
        valProd_self P v _ (T.erase j) (mem_erase.mpr ⟨hi',ha⟩)]
    simp
  obtain ⟨q,hq,hd⟩ := h i hi T
  obtain ⟨q',hq',hd'⟩ := h i hi (T.erase j)
  refine ⟨q*overlapVal (P j) (v j) (v i) false - q'*overlapVal (P j) (v j) (v i) true,?_,?_⟩
  · rw [hq,hq']
    simp only [map_mul,map_sub]
    ring
  exact (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hd (hb i hi j (mem_of_mem_erase hj) false)))
    (natDegree_mul_le.trans (Nat.add_le_add hd' (hb i hi j (mem_of_mem_erase hj) true))))

variable {v₀ g₀ : α → L[X]} {Γ : Finset α}

def usableRows (v₀ g₀ : α → L[X]) (Γ : Finset α) (m r b : ℕ) : Set U :=
  {p | p ∈ firstBox L m r ∧ ∀ a ∈ Γ, ∀ z : F, ∃ q : L[X],
    jet (v₀ a) z p = ι (g₀ a*q) ∧ q.natDegree ≤ b}

theorem rows_span (hv : Set.InjOn v (s : Set β)) (hp : ∀ j ∈ s, P j ≠ 0)
    (hs : s.card = m+1)
    (hcov : ∀ a ∈ Γ, coveredRows P v s R k (v₀ a) (g₀ a)) (r : ℕ) :
    (tailset L m 0 r : Set U) ⊆
      Submodule.span F (usableRows v₀ g₀ Γ m r (R+(k+178315))) := by
  let M := Submodule.span F (usableRows v₀ g₀ Γ m r (R+(k+178315)))
  have hraw {i : β} (hi : i ∈ s) {T : Finset β} (hT : T ⊆ s.erase i)
      (hr : T.card ≤ r) : rowProd P v (s.erase i) T ∈ firstBox L m r := by
    have e : (s.erase i).card = m := by rw [card_erase_of_mem hi,hs]; omega
    simpa only [e] using rowProd_mem P v hT hr
  have hgen {i : β} (hi : i ∈ s) {T : Finset β} (hT : T ⊆ s.erase i)
      (hr : T.card ≤ r) : rowProd P v (s.erase i) T ∈ M := by
    induction T using Finset.induction_on with
    | empty =>
      refine Submodule.subset_span ⟨hraw hi hT hr,?_⟩
      intro a ha z
      rw [jet_rowProd]
      obtain ⟨q,hq,hd⟩ := covered_centre (hcov a ha) hi
      exact ⟨q, congrArg ι hq, hd⟩
    | @insert j T hj ih =>
      obtain ⟨hj',ht⟩ := insert_subset_iff.mp hT
      have hr' : T.card ≤ r := by rw [card_insert_of_notMem hj] at hr; omega
      have he : rowEdge P v s (insert j T) i j ∈ M := by
        refine Submodule.subset_span ⟨?_,fun a ha => covered_edge (hcov a ha) hi hj' (mem_insert_self ..)⟩
        rw [rowEdge,erase_insert hj]
        exact (firstBox L m r).sub_mem (row_scale _ (hraw hi hT hr) _) (row_scale _ (hraw hi ht hr') _)
      apply row_cancel M (overlap_nonzero hp hv hi hj')
      rw [rowEdge,erase_insert hj] at he
      simpa only [sub_add_cancel] using M.add_mem he
        (row_scale _ (ih ht hr') (overlapVal (P j) (v j) (v i) true))
  intro p hp'
  obtain ⟨a,b,h₁,h₂,rfl⟩ := first_iff.mp hp'
  rw [← one_mul ((Y:U)^a * Z^b)]
  refine row_generate M hv hp hs ?_ h₁ h₂
  intro B hB hc T ht hr
  have he : ∃ i ∈ s, i ∉ B := by
    by_contra! hn
    have hsub : s ⊆ B := fun i hi => hn i hi
    have := card_le_card hsub
    omega
  obtain ⟨i,hi,hn⟩ := he
  have eq : B = s.erase i := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem hi,hs,hc]; omega)
    exact fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),hB hj⟩
  subst B
  rw [one_mul]
  exact hgen hi ht hr

theorem binary_abstract (hv : Set.InjOn v (s : Set β)) (hp : ∀ j ∈ s, P j ≠ 0)
    (hs : s.card = m+1)
    (hcov : ∀ a ∈ Γ, ∃ g, coveredRows P v s R k (v₀ a) g) :
    ∃ B : ℕ → Finset U,
      (∀ r, Submodule.span F (B r : Set U) = firstBox L m r) ∧
      ∀ a ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ r : ℕ, ∀ p ∈ B r, ∃ q : L[X],
        jet (v₀ a) z p = ι (g*q) ∧ q.natDegree ≤ R+(k+178315) := by
  choose! g hg using hcov
  have hs' (r : ℕ) :=
    Submodule.subset_span_finite_of_subset_span (rows_span hv hp hs hg r)
  choose B hB ht using hs'
  refine ⟨B,fun r => le_antisymm (Submodule.span_le.mpr (fun _ h => (hB r h).1))
        (Submodule.span_le.mpr (ht r)),?_⟩
  exact fun a ha z => ⟨g a,fun r p hp => (hB r hp).2 a ha z⟩

theorem clear_common_sq {D W : L[X]} (hd : D ≠ 0) (hw : W ≠ 0) (h : D.natDegree = 178315)
    (hh : (m+1)*121293 ≤ 83829 + W.natDegree) :
    ∃ g : L[X], ∀ p : L[X], W^2 ∣ D^2*p → p.natDegree ≤ m*(k+178315) →
      ∃ q, p = g*q ∧ q.natDegree ≤ (k+178315-2*121293)*m + 2*140851 := by
  let c := GCDMonoid.gcd (W^2) (D^2)
  obtain ⟨g,hg⟩ : c ∣ W^2 := gcd_dvd_left _ _
  have hww := pow_ne_zero 2 hw
  have hn : c ≠ 0 := left_ne_zero_of_mul (hg ▸ hww)
  have hn' : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hww)
  have hcg : (W^2).natDegree = c.natDegree + g.natDegree := by rw [hg,natDegree_mul hn hn']
  have hc : c.natDegree ≤ (D^2).natDegree :=
    natDegree_le_of_dvd (gcd_dvd_right (W^2) (D^2)) (pow_ne_zero 2 hd)
  rw [natDegree_pow] at hcg hc
  refine ⟨g,fun p hp he => ?_⟩
  have hq : W^2 ∣ c*p := dvd_gcd_mul_iff_dvd_mul.mpr hp
  rw [hg] at hq
  obtain ⟨q,hq⟩ := (mul_dvd_mul_iff_left hn).mp hq
  refine ⟨q,hq,?_⟩
  by_cases hq' : q=0
  · simp [hq']
  rw [hq,natDegree_mul hn' hq'] at he
  have hr : m*(k+178315) ≤ (k+178315-2*121293)*m + (2*121293)*m := by
    rw [←add_mul,mul_comm m]
    exact Nat.mul_le_mul_right m (by omega)
  omega

end TwoRows

variable {A : α → Bucket} {s Γ : Finset α} {m k : ℕ}
variable {v : α → L[X]} {node word : Fin 262144 → L}

def binaryPole (node : Fin 262144 → L) (A : α → Bucket) (j : α) : L[X] :=
  subVanishPoly node (A j)

theorem binary_outside (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k)
    (hs : s ⊆ Γ) (hc : s.card = m+1) {i : α} (hi : i ∈ Γ)
    (hu : s.card*121293 ≤ 83829 + load A s i) :
    ∃ g, coveredRows (binaryPole node A) v s ((k+178315-2*121293)*m + 2*140851) k (v i) g := by
  let D := subVanishPoly node (A i)
  let f (j : α) := subVanishPoly node (A i ∩ A j)
  let W := ∏ j ∈ s, f j
  have hf (j : α) (_ : j ∈ s) : f j ≠ 0 := subVanishPoly_ne_zero _ _
  have dw : W.natDegree = load A s i := by
    unfold W
    rw [natDegree_prod s f hf]
    simp only [f,subVanishPoly_natDegree,load,shared]
  have dd : D.natDegree = 178315 := by simp only [D,subVanishPoly_natDegree,hA i hi]
  obtain ⟨g,hg⟩ := clear_common_sq (k:=k) (m:=m) (show D ≠ 0 from subVanishPoly_ne_zero _ _)
    (show W ≠ 0 from prod_ne_zero_iff.mpr hf) dd (by rwa [dw,←hc])
  have hd (j) (hj : j ∈ s) : f j ∣ v i - v j := by
    refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl => ?_
    rw [Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
  have hdeg (j) (hj : j ∈ s) : (binaryPole node A j).natDegree ≤ 178315 := by
    simp only [binaryPole,subVanishPoly_natDegree,hA j (hs hj),le_refl]
  refine ⟨g,Or.inr ⟨fun a ha j hj => overlap_height (hdeg j hj) (hk j (hs hj)) (hk a (hs ha)),?_⟩⟩
  intro j hj T
  apply hg
  · have hvg : f j ∣ D := by
      unfold f D subVanishPoly
      exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
    have hfg (l) : f l ∣ binaryPole node A l := by
      unfold f binaryPole subVanishPoly
      exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
    unfold W valProd
    rw [←mul_prod_erase s f hj,mul_pow,←Finset.prod_pow]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hvg 2)
      (prod_dvd_prod_of_dvd _ _ fun l hl => overlap_dvd (hfg l) (hd l (mem_of_mem_erase hl)) _)
  unfold valProd
  apply (natDegree_prod_le _ _).trans
  have ht := sum_le_card_nsmul (s.erase j)
    (fun l => (overlapVal (binaryPole node A l) (v l) (v i) (decide (l ∈ T))).natDegree)
    (k+178315) (fun l hl => overlap_height (hdeg l (mem_of_mem_erase hl))
      (hk l (hs (mem_of_mem_erase hl))) (hk i hi) _)
  rwa [card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at ht

theorem binary_frame (m : ℕ) (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : ℕ → Finset U,
      (∀ r, Submodule.span F (B r : Set U) = firstBox L m r) ∧
      ∀ a ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ r : ℕ, ∀ p ∈ B r, ∃ q : L[X],
        jet (v a) z p = ι (g*q) ∧
          q.natDegree ≤ (k+178315-2*121293)*m + 2*140851 + (k+178315) := by
  by_cases h : m+1 ≤ Γ.card
  · obtain ⟨s,hs,hc,hgood⟩ := balanced_family A hA h
    refine binary_abstract (P:=binaryPole node A) (hv.mono hs)
      (fun j hj => subVanishPoly_ne_zero _ _) hc ?_
    intro i hi
    by_cases hi' : i ∈ s
    · exact ⟨_,Or.inl ⟨i,hi',rfl,rfl⟩⟩
    exact binary_outside hn hA he hk hs hc hi ((hgood i hi hi').trans (by split_ifs <;> omega))
  obtain ⟨s,hs,hc⟩ := Infinite.exists_superset_card_eq (Γ.image v) (m+1)
    (card_image_le.trans (by omega))
  refine binary_abstract (v:=id) (P:=fun _ => 1) (Function.injective_id.injOn)
    (fun _ _ => one_ne_zero) hc ?_
  exact fun i hi => ⟨_,Or.inl ⟨v i,hs (mem_image_of_mem v hi),rfl,rfl⟩⟩




theorem pair_common_four {D W : L[X]} (hd : D ≠ 0) (hw : W ≠ 0) (h : D.natDegree = 178315)
    (hh : (m+1)*121293 ≤ 83829 + W.natDegree) :
    ∃ g : L[X], ∀ p : L[X], W^4 ∣ D^4*p → p.natDegree ≤ 2*m*(k+178315) →
      ∃ q, p = g*q ∧ q.natDegree ≤ (k+178315-2*121293)*(2*m) + 4*140851 := by
  let c := GCDMonoid.gcd (W^4) (D^4)
  obtain ⟨g,hg⟩ : c ∣ W^4 := gcd_dvd_left _ _
  have hww := pow_ne_zero 4 hw
  have hn : c ≠ 0 := left_ne_zero_of_mul (hg ▸ hww)
  have hn' : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hww)
  have hcg : (W^4).natDegree = c.natDegree + g.natDegree := by rw [hg,natDegree_mul hn hn']
  have hc : c.natDegree ≤ (D^4).natDegree :=
    natDegree_le_of_dvd (gcd_dvd_right (W^4) (D^4)) (pow_ne_zero 4 hd)
  rw [natDegree_pow] at hcg hc
  refine ⟨g,fun p hp he => ?_⟩
  have hq : W^4 ∣ c*p := dvd_gcd_mul_iff_dvd_mul.mpr hp
  rw [hg] at hq
  obtain ⟨q,hq⟩ := (mul_dvd_mul_iff_left hn).mp hq
  refine ⟨q,hq,?_⟩
  by_cases hq' : q=0
  · simp [hq']
  rw [hq,natDegree_mul hn' hq'] at he
  have hr : 2*m*(k+178315) ≤ (k+178315-2*121293)*(2*m) + (2*121293)*(2*m) := by
    rw [←add_mul,mul_comm (2*m)]
    exact Nat.mul_le_mul_right (2*m) (by omega)
  omega

theorem pair_outside (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k)
    (hs : s ⊆ Γ) (hc : s.card = m+1) {i : α} (hi : i ∈ Γ)
    (hu : s.card*121293 ≤ 83829 + load A s i) :
    ∃ g, crossSite (binaryPole node A) v s m ((k+178315-2*121293)*(2*m) + 4*140851) k (v i) g := by
  let D := subVanishPoly node (A i)
  let f (j : α) := subVanishPoly node (A i ∩ A j)
  let W := ∏ j ∈ s, f j
  have hf (j : α) (_ : j ∈ s) : f j ≠ 0 := subVanishPoly_ne_zero _ _
  have dw : W.natDegree = load A s i := by
    unfold W
    rw [natDegree_prod s f hf]
    simp only [f,subVanishPoly_natDegree,load,shared]
  have dd : D.natDegree = 178315 := by simp only [D,subVanishPoly_natDegree,hA i hi]
  obtain ⟨g,hg⟩ := pair_common_four (k:=k) (m:=m) (show D ≠ 0 from subVanishPoly_ne_zero _ _)
    (show W ≠ 0 from prod_ne_zero_iff.mpr hf) dd (by rwa [dw,←hc])
  have hd (j) (hj : j ∈ s) : f j ∣ v i - v j := by
    refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl => ?_
    rw [Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
  have hdeg (j) (hj : j ∈ s) : (binaryPole node A j).natDegree ≤ 178315 := by
    simp only [binaryPole,subVanishPoly_natDegree,hA j (hs hj),le_refl]

  have hv (j) (hj : j ∈ s) := hk j (hs hj)
  have hvg (j) (_ : j ∈ s) : f j ∣ D := by
    unfold f D subVanishPoly
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
  have hfg (j) (_ : j ∈ s) : f j ∣ binaryPole node A j := by
    unfold f binaryPole subVanishPoly
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
  exact ⟨g,Or.inr ⟨hdeg,hv,hk i hi,D,f,hvg,hfg,hd,hg⟩⟩

theorem pair_frame (m : ℕ) (hn : Function.Injective node) (hA : ∀ i ∈ Γ, (A i).card = 178315)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ E : Finset U, Submodule.span F (E : Set U) = pairBox L m ∧
      ∀ a ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ E, ∃ q : L[X],
        jet (v a) z p = ι (g*q) ∧
          q.natDegree ≤ (k+178315-2*121293)*(2*m) + 4*140851 := by
  by_cases h : m+1 ≤ Γ.card
  · obtain ⟨s,hs,hc,hgood⟩ := balanced_family A hA h
    refine cross_abstract (k:=k) (P:=binaryPole node A) (hv.mono hs)
      (fun j hj => subVanishPoly_ne_zero _ _) hc ?_
    intro i hi
    by_cases hi' : i ∈ s
    · exact ⟨_,Or.inl ⟨i,hi',rfl,rfl⟩⟩
    exact pair_outside hn hA he hk hs hc hi ((hgood i hi hi').trans (by split_ifs <;> omega))
  obtain ⟨s,hs,hc⟩ := Infinite.exists_superset_card_eq (Γ.image v) (m+1)
    (card_image_le.trans (by omega))
  refine cross_abstract (k:=k) (v:=id) (P:=fun _ => 1) (Function.injective_id.injOn)
    (fun _ _ => one_ne_zero) hc ?_
  exact fun i hi => ⟨_,Or.inl ⟨v i,hs (mem_image_of_mem v hi),rfl,rfl⟩⟩

theorem row_tensor_span {B E H : Finset U}
    (h : Submodule.span F (E : Set U) = Submodule.span F (H : Set U)) :
    Submodule.span F (Finset.image₂ (· * ·) B E : Set U) =
      Submodule.span F (Finset.image₂ (· * ·) B H : Set U) := by
  have mono (V W : Finset U) (e : Submodule.span F (V : Set U) = Submodule.span F (W : Set U)) :
      Submodule.span F (Finset.image₂ (· * ·) B V : Set U) ≤
      Submodule.span F (Finset.image₂ (· * ·) B W : Set U) := by
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
    have hb' : b ∈ Submodule.span F (W : Set U) := e ▸ Submodule.subset_span hb
    rw [mul_comm]
    refine span_mul _ _ ?_ _ hb'
    intro q hq
    rw [mul_comm]
    exact Submodule.subset_span (Finset.mem_image₂.mpr ⟨a,ha,q,hq,rfl⟩)
  exact le_antisymm (mono _ _ h) (mono _ _ h.symm)

/-- Choose the shorter of the direct tail and the basis built from
products of the two contact rows. The common factor for the latter
is independent of the derivative budget. -/
theorem balanced_binary {d t u w : ℕ} (htd : t ≤ d)
    (hn : Function.Injective node) (hA : ∀ i ∈ Γ, 178315 ≤ (A i).card)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*(d-t)+(if 50 ≤ d-t then 115185 else 140851) +
          min (k*t) ((k+178315-2*121293)*(t-u)+2*140851+(k+178315)+k*min t u) := by
  by_cases cmp : k*t ≤ (k+178315-2*121293)*(t-u)+2*140851+(k+178315)+k*min t u
  · rw [min_eq_left cmp]
    exact balanced_unary htd hn hA he hv hk
  rw [min_eq_right (le_of_not_ge cmp)]
  choose! A' hs hc using fun i hi => exists_subset_card_eq (hA i hi)
  obtain ⟨B,hB,huse⟩ := balanced_powers (d-t) hn hc
    (fun i hi j hj => he i hi j (hs i hi hj)) hv hk
  obtain ⟨H,hH,huse'⟩ := binary_frame (t-u) hn hc
    (fun i hi j hj => he i hi j (hs i hi hj)) hv hk
  obtain ⟨E,hE,huse''⟩ := lift_binary (t:=t) (u:=u) (w:=w) hH hk huse'
  refine ⟨Finset.image₂ (· * ·) B E, (row_tensor_span hE).trans (product_span htd hB),?_⟩
  intro i hi z
  obtain ⟨g,hg⟩ := huse i hi z
  obtain ⟨g',hg'⟩ := huse'' i hi z
  refine ⟨g*g',fun p hp => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
  obtain ⟨q,hq,h₀⟩ := hg a ha
  obtain ⟨r,hr,h₁⟩ := hg' b hb
  refine ⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
  rw [map_mul,hq,hr,←map_mul,mul_mul_mul_comm]



theorem pair_tail_eq {t u : ℕ} (ht : 2*u ≤ t) :
    Finset.image₂ (· * ·) (tailset L (t-2*u) 0 (t-2*u)) (tailset L (2*u) u (2*u)) =
      tailset L t u t := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_image₂.mp hp
    obtain ⟨a,b,ha,hb,rfl⟩ := first_iff.mp hx
    obtain ⟨i,j,c,hi,hj,hc,rfl⟩ := binary_tail_spec.mp hy
    refine binary_tail_spec.mpr ⟨a+i,b+j,c,by omega,by omega,hc,?_⟩
    rw [pow_add,pow_add]
    ring
  intro hp
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := binary_tail_spec.mp hp
  let j := min b (2*u-2*c)
  let i := min a (2*u-c-j)
  have hj : j ≤ b := min_le_left _ _
  have hi : i ≤ a := min_le_left _ _
  have he : a-i+(b-j) ≤ t-2*u := by unfold i j; omega
  refine Finset.mem_image₂.mpr ⟨_,first_iff.mpr ⟨a-i,b-j,he,by omega,rfl⟩,
    _,binary_tail_spec.mpr ⟨i,j,c,by unfold i j;omega,by unfold j;omega,hc,rfl⟩,?_⟩
  rw [←mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

theorem balanced_pair {d t u : ℕ} (htd : t ≤ d) (ht : 2*u ≤ t)
    (hn : Function.Injective node) (hA : ∀ i ∈ Γ, 178315 ≤ (A i).card)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u t 0)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*(d-t)+(if 50 ≤ d-t then 115185 else 140851) +
          ((k+178315-2*121293)*(2*u)+4*140851+k*(t-2*u)) := by
  choose! A' hs hc using fun i hi => exists_subset_card_eq (hA i hi)
  obtain ⟨B,hB,huse⟩ := balanced_powers (d-t) hn hc
    (fun i hi j hj => he i hi j (hs i hi hj)) hv hk
  obtain ⟨E,hE,huse'⟩ := pair_frame u hn hc
    (fun i hi j hj => he i hi j (hs i hi hj)) hv hk
  unfold pairBox at hE
  let H := Finset.image₂ (· * ·) (tailset L (t-2*u) 0 (t-2*u)) E
  have hH : Submodule.span F (H : Set U) = Submodule.span F (tailset L t u t : Set U) := by
    unfold H
    rw [row_tensor_span hE, pair_tail_eq ht]
  refine ⟨Finset.image₂ (· * ·) B H, (row_tensor_span hH).trans (product_span htd hB),?_⟩
  intro i hi z
  obtain ⟨g,hg⟩ := huse i hi z
  obtain ⟨g',hg'⟩ := huse' i hi z
  refine ⟨g*g',fun p hp => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hp
  obtain ⟨e,he',f,hf,rfl⟩ := Finset.mem_image₂.mp hb
  obtain ⟨q,hq,h₀⟩ := hg a ha
  obtain ⟨r,hr,h₁⟩ := hg' f hf
  obtain ⟨l,hl,h₂⟩ := tail_jet _ he' _ (hk i hi) z
  refine ⟨q*(r*l),?_,natDegree_mul_le.trans (Nat.add_le_add h₀
    (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)))⟩
  rw [map_mul,map_mul,hq,hr,hl,←map_mul,←map_mul]
  congr 1
  ring

theorem balanced {d t u w : ℕ} (htd : t ≤ d)
    (hn : Function.Injective node) (hA : ∀ i ∈ Γ, 178315 ≤ (A i).card)
    (he : ∀ i ∈ Γ, ∀ j ∈ A i, (v i).eval (node j) = word j)
    (hv : Set.InjOn v Γ) (hk : ∀ i ∈ Γ, (v i).natDegree ≤ k) :
    ∃ B : Finset U, (Submodule.span F (B : Set U) =
      Submodule.span F ((fun m => MvPolynomial.monomial m (1 : F)) '' Support4Cap d t u w 0)) ∧
      ∀ i ∈ Γ, ∀ z : F, ∃ g : L[X], ∀ p ∈ B, ∃ q : L[X], jet (v i) z p = ι (g*q) ∧
        q.natDegree ≤ (k-121293)*(d-t)+(if 50 ≤ d-t then 115185 else 140851) +
          (let b := min (k*t) ((k+178315-2*121293)*(t-u)+2*140851+(k+178315)+k*min t u)
           if w=t ∧ 2*u≤t ∧ t≤2*u+1 then
             min b ((k+178315-2*121293)*(2*u)+4*140851+k*(t-2*u))
           else b) := by
  by_cases h : w=t ∧ 2*u≤t ∧ t≤2*u+1
  · simp only [if_pos h]
    by_cases cmp : min (k*t) ((k+178315-2*121293)*(t-u)+2*140851+(k+178315)+k*min t u) ≤
        (k+178315-2*121293)*(2*u)+4*140851+k*(t-2*u)
    · rw [min_eq_left cmp]
      exact balanced_binary htd hn hA he hv hk
    rw [min_eq_right (le_of_not_ge cmp),h.1]
    exact balanced_pair htd h.2.1 hn hA he hv hk
  simp only [if_neg h]
  exact balanced_binary htd hn hA he hv hk

end Koala7014.ShiftedBasis.RevisedCompression
end
