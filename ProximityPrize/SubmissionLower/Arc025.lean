import ProximityPrize.SubmissionLower.Arc024

set_option linter.all false
set_option Elab.async false

section UnitArc025
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def row (a w q t : ℕ) := (Contact.entries a w w).filter (fun x => tail x+q=t)

theorem row_split (a w q t : ℕ) :
    (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card := by
  have he : strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w w <;> simp [row,strip,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_mono (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    Monotone (tailView φ a w) :=
  fun _ _ hrs => Submodule.map_mono (tail_mono a w hrs)

theorem view_start (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    tailView φ a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
  rw [hz,map_zero]
  exact zero_mem _

def increment (a w b u q t : ℕ) := (row a w 0 t).card-(row (a-b) (w-u) q t).card

theorem view_increment (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (t : ℕ) :
    finrank E (tailView φ a w (t+1)) = finrank E (tailView φ a w t)+
      increment a w H.totalDegree (idx H) (width H) t ∧
    (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card := by
  have hm := Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sum hp hh hb hu t
  have h₂ := tail_rank_sum hp hh hb hu (t+1)
  have he := row_split a w 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  unfold increment
  omega

def roof (φ : MvPolynomial Coord E →ₐ[E] L) (l a w t : ℕ) :=
  palette l (tailView φ a w t)

theorem roof_mono (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) :
    Monotone (roof φ l a w) := fun _ _ ht => palette_mono le_rfl (view_mono φ a w ht)

theorem roof_start (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) : roof φ l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roof,view_start] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finite : Module.Finite E (roof φ l a w t) := palette_finite

theorem roof_increment (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (l t : ℕ) :
    finrank E (roof φ l a w (t+1)) = finrank E (roof φ l a w t)+
      (l+1)*increment a w H.totalDegree (idx H) (width H) t := by
  rw [roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]

end Aster71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

def castJet (k : Type) [Field k] {E L : Type} [Field E] [Field L] [Algebra E L]
    [Algebra (Polynomial k) E] (φ : MvPolynomial Coord E →ₐ[E] L) : Form k →+* L :=
  φ.toRingHom.comp (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E))

def project (k : Type) [Field k] {E L : Type} [Field E] [Field L] [Algebra E L]
    [Algebra (Polynomial k) E] (φ : MvPolynomial Coord E →ₐ[E] L) : Labels k →+* Polynomial L :=
  Polynomial.mapRingHom (castJet k φ)

theorem project_coeff (P : Labels k) (φ : MvPolynomial Coord E →ₐ[E] L) (i : ℕ) :
    (project k φ P).coeff i=φ (toE (P.coeff i)) := Polynomial.coeff_map (p:=P) (castJet k φ) i

theorem project_zero (hp : principal φ (toE H)) (hh : Raw.Atom R H) :
    project k φ P=0 ↔ LC H ∣ P := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro he i
    rw [←Raw.local_dvd (E:=E) hh.prime hh.degree_pos,←hp,←project_coeff,he,Polynomial.coeff_zero]
  intro he
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [project_coeff,Polynomial.coeff_zero,hp,Raw.local_dvd hh.prime hh.degree_pos]
  exact he i

theorem project_constant (φ : MvPolynomial Coord E →ₐ[E] L) (A : Polynomial k) :
    project k φ (LC (cc A))=algebraMap E (Polynomial L) (ν A) := by
  change (LC (cc A)).map (castJet k φ)=_
  rw [Polynomial.map_C,castJet,RingHom.comp_apply,MvPolynomial.map_C]
  exact congrArg Polynomial.C (φ.commutes (ν A))

theorem project_faithful (hp : principal φ (toE H)) (hh : Raw.Atom R H) :
    faithful H E (project k φ) := by
  intro t p A h
  rw [←project_zero hp hh,map_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [map_mul,project_constant,Algebra.smul_def]

theorem project_cap (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rack k l a w) :
    project k φ P ∈ roof φ l a w (w+1) := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_mem.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_mem.mpr ⟨ha,hw,by rw [tail_eq];rw [ord_eq] at hw;omega⟩

end Aster71.Banner
end
end

/- AsterBannerInterpolate71 -/
section
/-! The complete dimension comparison for grid and translated-pole interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}

open Raw
variable {bdr : ℕ → ℕ}

def towerSpace (φ : MvPolynomial Coord E →ₐ[E] L) (pin msg : ι → k) (μ : ι → ℕ)
    (H : Form k) (D : Polynomial k) (π : Labels k →ₗ[k] Labels k)
    (l a w d n r : ℕ) :=
  fleet E (project k φ) (layer (archive pin msg μ H D π l a w d n) H l a w d n r)

structure Funding (b u L h l a w m e δ c : ℕ) : Prop where
  meter : Meter b u a w m e δ
  large : w≤a
  small : w-u≤a-b
  labels : a≤l
  whole : L≤limitAt (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e+96*131071
  extra : debit l a w b u (limitAt (131071+h) L m e) h δ c +
    (l+1)*sliverAmt a b w u (limitAt (131071+h) L m e) L <
    credit l a w b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolate (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have h₁ := archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  exact sieve (project_faithful hφ hh) archive_le (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (physically_le (archive_le hP))) ht h₁

end Aster71.Banner
end
end

/- AsterBannerAt71 -/
section
/-! An evaluated label coefficient inherits physical height, all grid contacts, and its rationally reduced height. -/
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}

variable {V : Submodule k (Form k)}

theorem label_power (z : k) (i j : ℕ) : atLabel z i (LV^j)=
    cc (Polynomial.C ((Polynomial.taylor z (Polynomial.X^j)).coeff i)) := by
  let g : k →+* Form k := (cc).comp Polynomial.C
  have h := Polynomial.coeff_map (p:=Polynomial.taylor z (Polynomial.X^j)) g i
  rw [Polynomial.map_taylor,Polynomial.map_pow,Polynomial.map_X] at h
  exact h

theorem label_mem (hp : P∈palette l V) (z : k) (i : ℕ) : atLabel z i P ∈ V := by
  obtain ⟨hd,hf⟩ := mem_palette.mp hp
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [label_mul,label_power,mul_comm,←inner_smul]
  exact Submodule.smul_mem _ _ (hf j)

theorem label_height (hp : P ∈ retain H l a w d n r) (z : k) (i : ℕ) :
    ∃ A : Polynomial k,A≠0 ∧ ∃ G ∈ physical k a w w d (A.natDegree+n-r),
      H ∣ cc A*atLabel z i P-G := by
  obtain ⟨A,hA,h₁⟩ := hp
  obtain ⟨Q,hQ,F,hF⟩ := in_ceiling.mp h₁
  have he := congrArg (atLabel z i) hF
  rw [map_sub,label_mul,label_mul] at he
  exact ⟨A,hA,_,label_mem hQ z i,_,he⟩

theorem label_grid (hp : P ∈ archive pin msg μ H D π l a w d n) (z : k) (i : ℕ) :
    congruent pin msg μ H (atLabel z i P) :=
  (in_reserve.mp (label_mem (in_archive.mp hp).1 z i)).2

theorem label_pole {T : Type} [CommRing T] {φ : Form k →+* T}
    {A : Axis k} {g₀ : Polynomial k} {z : k}
    (hr : A.residue D z g₀) (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀))
    (hp : P ∈ archive pin msg μ H D (A.swap l) l a w d n) (i : ℕ) :
    ∃ G,φ (cc D)^(a-i) ∣ φ (cc (A.determinant^l)*atLabel z i P-H*G) := by
  obtain ⟨Q,hQ,hc⟩ := (in_archive.mp hp).2
  exact Axis.pull hr ht (physically_le (archive_le hp)) (in_rack.mp hQ).1 hc i

end Aster71.Banner
end
end

/- AsterSprigBound71 -/
section
/-! Signed degree bounds permit a negative offset after dividing by the hit locator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def Under (L : ℤ) (A : Polynomial k) := A≠0 → (A.natDegree:ℤ)≤L

namespace Under

theorem zero (L : ℤ) : Under L (0 : Polynomial k) := fun h => (h rfl).elim

theorem mono (hA : Under L A) (hh : L≤M) : Under M A := fun hn => (hA hn).trans hh

theorem add (hA : Under L A) (hB : Under L B) : Under L (A+B) := by
  by_cases ha : A=0
  · rwa [ha,zero_add]
  by_cases hb : B=0
  · rwa [hb,add_zero]
  intro _
  have hh := Polynomial.natDegree_add_le A B
  have := hA ha
  have := hB hb
  omega

theorem neg (hA : Under L A) : Under L (-A) := by
  intro hn
  rw [Polynomial.natDegree_neg]
  exact hA (neg_ne_zero.mp hn)

theorem mul (hA : Under L A) (hB : Under M B) : Under (L+M) (A*B) := by
  intro hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [Polynomial.natDegree_mul ha hb,Nat.cast_add]
  exact add_le_add (hA ha) (hB hb)

theorem cancel (ha : A ≠ 0) (h : Under L (A*B)) : Under (L-A.natDegree) B := by
  intro hb
  have he := h (mul_ne_zero ha hb)
  rw [Polynomial.natDegree_mul ha hb] at he
  omega

theorem sum {ι : Type} {s : Finset ι} {f : ι → Polynomial k}
    (hh : ∀ i ∈ s,Under L (f i)) : Under L (∑ i∈s,f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [sum_empty];exact zero _
  | cons i s hi ih =>
    rw [sum_cons]
    simp only [forall_mem_cons] at hh
    exact hh.1.add (ih hh.2)

end Under

def Slope (g : ℕ) (L : ℤ) (F : Form k) :=
  ∀ x : Shape,Under (L+g*(x.degree:ℤ)) (F.coeff x)

theorem slope_nat : Slope g h F ↔ TiltBound g h F := by
  constructor
  · intro he x
    by_cases hx : F.coeff x = 0
    · rw [hx,Polynomial.natDegree_zero];exact Nat.zero_le _
    exact_mod_cast he x hx
  intro he x _
  exact_mod_cast he x

namespace Slope

theorem mono (hf : Slope g L F) (hh : L≤M) : Slope g M F :=
  fun x => (hf x).mono (add_le_add_left hh _)

theorem add (hf : Slope g L F) (ht : Slope g L G) : Slope g L (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (hf x).add (ht x)

theorem neg (hf : Slope g L F) : Slope g L (-F) := by
  intro x
  rw [MvPolynomial.coeff_neg]
  exact (hf x).neg

theorem mul (hf : Slope g L F) (ht : Slope g M G) : Slope g (L+M) (F*G) := by
  intro x
  rw [MvPolynomial.coeff_mul]
  apply Under.sum
  rintro ⟨i,j⟩ hij
  have he : i+j=x := mem_antidiagonal.mp hij
  subst x
  rw [map_add,Nat.cast_add,mul_add]
  exact ((hf i).mul (ht j)).mono (by omega)

theorem cancel (ha : A≠0) (hf : Slope g L (cc A*F)) :
    Slope g (L-A.natDegree) F := by
  intro x
  have hx := hf x
  rw [MvPolynomial.coeff_C_mul] at hx
  exact (Under.cancel ha hx).mono (by omega)

theorem zero (g : ℕ) (L : ℤ) : Slope g L (0:Form k) := by
  intro x
  rw [MvPolynomial.coeff_zero]
  exact Under.zero _

end Slope
end Aster71.Sprig
end
end

/- AsterSprigCorrection71 -/
section
/-! Finite polynomial correction for an implicit equation with normalized linear term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def Deep (n : ℕ) (F : Form k) := F ∈ idealOfVars Coord (Polynomial k)^n

theorem deep_iff : Deep n F ↔ ∀ x : Shape,x.degree<n → F.coeff x=0 :=
  mem_pow_idealOfVars_iff' ..

theorem deep_one : Deep 1 F ↔ constantCoeff F=0 := by
  rw [deep_iff]
  constructor
  · intro he
    exact he 0 (by simp)
  intro he x hx
  have hz : x=0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
  subst x
  exact he

theorem Deep.mul (hF : Deep m F) (hG : Deep n G) : Deep (m+n) (F*G) := by
  rw [Deep,pow_add]
  exact Ideal.mul_mem_mul hF hG

theorem Deep.right (hF : Deep n F) (G : Form k) : Deep n (F*G) :=
  Ideal.mul_mem_right _ _ hF

theorem Deep.left (hF : Deep n F) (G : Form k) : Deep n (G*F) :=
  Ideal.mul_mem_left _ _ hF

theorem Deep.cc (hF : Deep n F) (hn : 0<n) : constantCoeff F=0 :=
  deep_iff.mp hF 0 (by simpa)

theorem Slope.sub (hF : Slope g L F) (hG : Slope g L G) : Slope g L (F-G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

theorem Slope.quad (hF : Slope g (-L) F) (hG : Slope g 0 G)
    (hH : Slope g L H) (hQ : Slope g (-L) Q) :
    Slope g (-L) (F+G*Q+H*Q^2) := by
  rw [sq,←mul_assoc]
  refine (hF.add ((hG.mul hQ).mono (by omega))).add ?_
  exact ((hH.mul hQ).mul hQ).mono (by omega)

theorem correct (hf : constantCoeff F=0) (hg : constantCoeff G=1)
    (hF : Slope g (-L) F) (hG : Slope g 0 G) (hH : Slope g L H) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope g (-L) Q ∧ Deep (n+1) (F+G*Q+H*Q^2) := by
  induction n with
  | zero =>
    refine ⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
    simp [hf]
  | succ n ih =>
    obtain ⟨Q,hq,hQ,h⟩ := ih
    let V := F+G*Q+H*Q^2
    have hv : constantCoeff V=0 := h.cc (Nat.succ_pos _)
    refine ⟨Q-V,by rw [map_sub,hq,hv,sub_zero],hQ.sub (hF.quad hG hH hQ),?_⟩
    have hx : Deep 1 (1-G-2*H*Q+H*V) := by
      rw [deep_one]
      simp [hq,hg,hv]
    have he : F+G*(Q-V)+H*(Q-V)^2=V*(1-G-2*H*Q+H*V) := by unfold V;ring
    rw [he]
    exact h.mul hx

end Aster71.Sprig
end
end

/- AsterSprigDial71 -/
section
/-! Scale the perturbation parameters by a power of the normalized separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def dial (A : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => cc A*xx i

theorem dial_var (A : Polynomial k) (i : Coord) : dial A (xx i)=cc A*xx i := aeval_X ..

theorem dial_mon (A : Polynomial k) (x : Shape) (P : Polynomial k) :
    dial A (monomial x P) = monomial x (A^x.degree*P) := by
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (dial A),dial_var,mul_pow]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_pow,deg_eq]
  rw [show ∑ i,x i=x 0+x 1+x 2+x 3 by simp [Fin.sum_univ_succ,add_assoc]]
  ring

theorem dial_coeff (A : Polynomial k) (F : Form k) (x : Shape) :
    (dial A F).coeff x=A^x.degree*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [dial_mon,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

def shave (A : Polynomial k) (e c : ℕ) (F : Form k) :=
  ∑ x ∈ F.support,monomial x (A^(e*x.degree-c)*F.coeff x)

theorem shave_coeff (A : Polynomial k) (e c : ℕ) (F : Form k) (x : Shape) :
    (shave A e c F).coeff x=A^(e*x.degree-c)*F.coeff x := by
  rw [shave,MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

theorem shave_origin (A : Polynomial k) (e c : ℕ) (F : Form k) :
    constantCoeff (shave A e c F)=constantCoeff F := by
  change (shave A e c F).coeff 0=F.coeff 0
  rw [shave_coeff,map_zero,mul_zero,Nat.zero_sub,pow_zero,one_mul]

theorem degree_cut (hc : c≤e) (hf : c=0 ∨ constantCoeff F=0) (hx : F.coeff x≠0) :
    c ≤ e*x.degree := by
  rcases hf with rfl|hf
  · exact Nat.zero_le _
  have hh : x.degree ≠ 0 := fun he => hx (by rw [(Finsupp.degree_eq_zero_iff x).mp he];exact hf)
  exact hc.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh))

theorem shave_eq (A : Polynomial k) (hc : c≤e) (hf : c=0 ∨ constantCoeff F=0) :
    dial (A^e) F=cc (A^c)*shave A e c F := by
  ext x : 1
  rw [dial_coeff,MvPolynomial.coeff_C_mul,shave_coeff,←pow_mul,←mul_assoc,←pow_add]
  by_cases hx : F.coeff x=0
  · rw [hx,mul_zero,mul_zero]
  rw [Nat.add_sub_of_le (degree_cut hc hf hx)]

end Aster71.Sprig
end
end

/- AsterSprigRate71 -/
section
/-! The normalization saves exactly one separant on the linear term and e on the constant term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

theorem shave_rate (hA : A.natDegree≤δ) (hF : Slope g L F)
    (hc : c≤e) (hf : c=0 ∨ constantCoeff F=0) :
    Slope (g+e*δ) (L-(c:ℤ)*δ) (shave A e c F) := by
  intro x hx
  rw [shave_coeff] at hx ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  rw [Polynomial.natDegree_mul h₁ h₂,Polynomial.natDegree_pow,Nat.cast_add]
  have h₃ := Nat.mul_le_mul_left (e*x.degree-c) hA
  have h₄ := degree_cut hc hf h₂
  refine (add_le_add (Int.ofNat_le.mpr h₃) (hF x h₂)).trans ?_
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₄]
  apply le_of_eq
  ring

theorem dial_rate (hA : A.natDegree≤δ) (hF : Slope g L F) (e : ℕ) :
    Slope (g+e*δ) L (dial (A^e) F) := by
  rw [shave_eq A (Nat.zero_le e) (Or.inl rfl),pow_zero,map_one,one_mul]
  simpa using shave_rate hA hF (Nat.zero_le e) (Or.inl rfl)

theorem origin_bound (hF : Slope g δ F) : (constantCoeff F).natDegree≤δ := by
  exact (slope_nat.mp hF 0).trans (by simp)

theorem normalize_linear (hG : Slope g δ G) (he : 1≤e) :
    ∃ R : Form k,constantCoeff R=1 ∧ Slope (g+e*δ) 0 R ∧
      dial (constantCoeff G^e) G=cc (constantCoeff G)*R := by
  let A := constantCoeff G
  have hA := origin_bound hG
  have hc : Slope g δ (cc A) := slope_nat.mpr (TiltBound.const hA g)
  have h₀ : constantCoeff (G-cc A)=0 := by simp [A]
  let T := shave A e 1 (G-cc A)
  refine ⟨1+T,?_,?_,?_⟩
  · rw [map_add,map_one,show constantCoeff T=_ from shave_origin ..,h₀,add_zero]
  · have h₁ : Slope (g+e*δ) 0 (1:Form k) := by
      simpa using slope_nat.mpr (TiltBound.num (k:=k) (g+e*δ) 1)
    have h₂ := shave_rate hA (hG.sub hc) he (Or.inr h₀)
    exact h₁.add (by simpa [T,A] using h₂)
  have hx := shave_eq A he (Or.inr h₀)
  rw [map_sub,algHom_C,algebraMap_eq,pow_one] at hx
  rw [mul_add,mul_one,add_comm]
  exact sub_eq_iff_eq_add.mp hx

end Aster71.Sprig
end
end

/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

theorem solve_mul (F G H Q : Form k) (A : Polynomial k) (he : e=0 ∧ H=0 ∨ e=1) :
    cc (A^(e+1))*F+(cc A*G)*(cc (A^e)*Q)+H*(cc (A^e)*Q)^2 =
      cc (A^(e+1))*(F+G*Q+H*Q^2) := by
  rcases he with ⟨rfl,rfl⟩|rfl
  · simp;ring
  rw [map_pow,map_pow]
  ring

theorem solve_aux (hF : Slope g ((δ:ℤ)-γ) F) (hf : constantCoeff F=0)
    (hG : Slope g δ G) (hH : Slope g ((γ:ℤ)+e*δ) H)
    (he : e=0 ∧ H=0 ∨ e=1) (hA : A=constantCoeff G) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope (g+(e+1)*δ) (-(γ:ℤ)) Q ∧
      Deep (n+1) (dial (A^(e+1)) F+dial (A^(e+1)) G*Q+dial (A^(e+1)) H*Q^2) := by
  have ha : A.natDegree≤δ := hA.symm ▸ origin_bound hG
  let L' : ℤ := γ+e*δ
  let U := shave A (e+1) (e+1) F
  have hu : constantCoeff U=0 := (shave_origin ..).trans hf
  have hU : Slope (g+(e+1)*δ) (-L') U := by
    have hx := shave_rate ha hF (le_rfl : e+1≤e+1) (Or.inr hf)
    apply hx.mono
    unfold L'
    push_cast
    linarith
  obtain ⟨V,hv,hV,hy⟩ := normalize_linear hG (show 1≤e+1 by omega)
  rw [←hA] at hy
  obtain ⟨Q,hq,hQ,h⟩ := correct hu hv hU hV (dial_rate ha hH (e+1)) n
  refine ⟨cc (A^e)*Q,by rw [map_mul,hq,mul_zero],?_,?_⟩
  · have hb : (A^e).natDegree≤e*δ := by
      rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left _ ha
    have hz := slope_nat.mpr (TiltBound.const hb (g+(e+1)*δ))
    refine (hz.mul hQ).mono ?_
    unfold L'
    push_cast
    linarith
  have hh : e=0 ∧ dial (A^(e+1)) H=0 ∨ e=1 := by
    rcases he with ⟨he,hz⟩|he
    · exact Or.inl ⟨he,by rw [hz,map_zero]⟩
    exact Or.inr he
  rw [shave_eq A (le_rfl : e+1≤e+1) (Or.inr hf),hy,solve_mul _ _ _ _ _ hh]
  exact h.left _

theorem solve (hF : Slope g ((δ:ℤ)-γ) F) (hf : constantCoeff F=0)
    (hG : Slope g δ G) (hH : Slope g ((γ:ℤ)+δ) H)
    (he : e=1 ∧ H=0 ∨ e=2) (hA : A=constantCoeff G) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope (g+e*δ) (-(γ:ℤ)) Q ∧
      Deep (n+1) (dial (A^e) F+dial (A^e) G*Q+dial (A^e) H*Q^2) := by
  rcases he with ⟨rfl,rfl⟩|rfl
  · exact solve_aux (e:=0) hF hf hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) hA n
  exact solve_aux (e:=1) hF hf hG (by simpa using hH) (Or.inr rfl) hA n

end Aster71.Sprig
end
end

/- AsterSprigTaylor71 -/
section
/-! An exact second-order Taylor identity in the highest derivative. Twice the expression avoids divisions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def raise (v : Coord → Form k) (F : Form k) : Coord → Form k :=
  ![v 0,v 1,v 2,v 3+F]

def bottom (x : Shape) (P : Polynomial k) :=
  cc P*xx 0^x 0*xx 1^x 1*xx 2^x 2

theorem bottom_der (x : Shape) (P : Polynomial k) : pderiv 3 (bottom x P)=0 := by
  simp [bottom,pderiv_X]

theorem bottom_fix (x : Shape) (P : Polynomial k) (v : Coord → Form k) (F : Form k) :
    aeval (raise v F) (bottom x P)=aeval v (bottom x P) := by
  simp [bottom,raise]

theorem top_taylor (hF : pderiv 3 F=0)
    (v : Coord → Form k) (Q : Form k) (hf : aeval (raise v Q) F=aeval v F)
    (hi : i≤2) :
    2*aeval (raise v Q) (F*xx 3^i)=2*aeval v (F*xx 3^i)+
      (2*aeval v (pderiv 3 (F*xx 3^i)))*Q+
      aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2 := by
  simp [raise] at hf
  interval_cases i <;> simp [sq,hF,raise,hf] <;> ring

theorem mono_taylor (x : Shape) (P : Polynomial k) (v : Coord → Form k) (Q : Form k)
    (hi : x 3≤2) :
    2*aeval (raise v Q) (monomial x P)=2*aeval v (monomial x P)+
      (2*aeval v (pderiv 3 (monomial x P)))*Q+
      aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2 := by
  rw [mono_eq]
  exact top_taylor (bottom_der x P) v Q (bottom_fix x P v Q) hi

theorem quadratic (hh : Raw.index H≤8) (v : Coord → Form k) (Q : Form k) :
    2*aeval (raise v Q) H=2*aeval v H+
      (2*aeval v (pderiv 3 H))*Q+
      aeval v (pderiv 3 (pderiv 3 H))*Q^2 := by
  rw [H.as_sum]
  simp only [map_sum,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun x hx => mono_taylor x _ v Q ?_
  have h₀ : ord x ≤8 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
  rw [ord_eq] at h₀
  omega

theorem second_zero (hh : Raw.index H≤5) : pderiv 3 (pderiv 3 H)=0 := by
  rw [H.as_sum,map_sum,map_sum]
  refine sum_eq_zero fun x hx => ?_
  have h₀ : ord x ≤5 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
  rw [ord_eq] at h₀
  have he : x 3=0 ∨ x 3=1 := by omega
  rw [mono_eq]
  change pderiv 3 (pderiv 3 (bottom x (H.coeff x)*xx 3^x 3))=0
  rcases he with he|he <;> simp [he,bottom_der]

end Aster71.Sprig
end
end

/- AsterSprigBundle71 -/
section
/-! A single polynomial recording all local contact orders at the designated hits. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

def bundle (pin : ι → k) (J : Finset ι) (μ : ι → ℕ) :=
  ∏ i ∈ J,localX (pin i)^μ i

theorem bundle_monic (pin : ι → k) (J : Finset ι) (μ : ι → ℕ) :
    (bundle pin J μ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _

theorem bundle_degree (pin : ι → k) (J : Finset ι) (μ : ι → ℕ) :
    (bundle pin J μ).natDegree=∑ i ∈ J,μ i := by
  rw [bundle,Polynomial.natDegree_prod_of_monic _ _
    (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
  simp [localX,Polynomial.natDegree_pow]

theorem bundle_dvd (hi : Function.Injective pin)
    (hx : ∀ i ∈ J,localX (pin i)^μ i ∣ P) : bundle pin J μ ∣ P :=
  prod_dvd_of_coprime (fun _ _ _ _ he =>
    (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right) hx

theorem bundle_form (hi : Function.Injective pin)
    (hx : ∀ i ∈ J,lineX (pin i)^μ i ∣ F) : cc (bundle pin J μ) ∣ F := by
  rw [C_dvd_iff_dvd_coeff]
  refine fun x => bundle_dvd hi fun i hj => ?_
  have he := hx i hj
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
  exact he x

theorem local_factor {i : ι} (hi : i∈J) : localX (pin i) ∣ locator pin J :=
  dvd_prod_of_mem _ hi

theorem locator_contact (hi : Function.Injective pin)
    (hf : ∀ i ∈ J,lineX (pin i)^(μ i-j) ∣ F) :
    cc (bundle pin J μ) ∣ cc ((locator pin J)^j)*F := by
  apply bundle_form hi
  intro i hj
  have hx : lineX (pin i)^j ∣ cc ((locator pin J)^j) := by
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (map_dvd cc (local_factor hj)) _
  have hd := mul_dvd_mul hx (hf i hj)
  rw [←pow_add] at hd
  exact (pow_dvd_pow _ (by omega)).trans hd

theorem Slope.twice (hf : Slope g L F) : Slope g L (2*F) := by
  rw [two_mul]
  exact hf.add hf

theorem strip_rate (hi : Function.Injective pin)
    (hf : ∀ i ∈ J,lineX (pin i)^(μ i-j) ∣ F) (hF : TiltBound g h F) :
    ∃ Q : Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*F ∧
      Slope g ((j:ℤ)*J.card+h-↑(∑ i∈J,μ i)) Q := by
  obtain ⟨Q,hq⟩ := locator_contact hi hf
  refine ⟨Q,hq.symm,?_⟩
  have hl : ((locator pin J)^j).natDegree ≤ j*J.card := by
    rw [Polynomial.natDegree_pow,locator_degree]
  have he := slope_nat.mpr ((TiltBound.const hl g).mul hF)
  rw [hq] at he
  have hx := Slope.cancel (bundle_monic ..).ne_zero he
  rwa [bundle_degree,Nat.cast_add,Nat.cast_mul] at hx

end Aster71.Sprig
end
end

/- AsterSprigHit71 -/
section
/-! Regular hit data and the constant term of the perturbed physical substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

theorem perturb_origin (P Z₀ : Polynomial k) (i : Coord) :
    constantCoeff (perturb P Z₀ i)=state P i := by
  rw [perturb,Pi.add_apply,arc_eq]
  fin_cases i <;> simp

theorem trial_origin (P Z₀ : Polynomial k) (F : Form k) :
    constantCoeff (aeval (perturb P Z₀) F)=eval (state P) F := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [aeval_C,algebraMap_eq,constantCoeff_C,eval_C]
  | add F G h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | mul_X F i ih => rw [map_mul,map_mul,map_mul,ih,aeval_X,perturb_origin,eval_X]

theorem second_cost (h : pderiv 3 (pderiv 3 F)≠0) (d : ℕ) :
    altitude d (pderiv 3 (pderiv 3 F))+2*d ≤ altitude d F := by
  have h₁ := partial_height 3 h d
  have h₂ := partial_height 3 (show pderiv 3 F≠0 from fun he => h (by rw [he,map_zero])) d
  omega

structure Hit (pin msg : ι → k) (J : Finset ι) (μ : ι → ℕ) (H : Form k)
    (P Z₀ : Polynomial k) (d γ δ g : ℕ) : Prop where
  inj : Function.Injective pin
  count : J.card=d+γ
  degree : P.natDegree≤d
  reach : Z₀.natDegree≤d+g
  hits : ∀ i ∈ J,P.eval (pin i)=msg i
  zero : ∀ i ∈ J,Z₀.eval (pin i)=0
  contact : ∀ i,Precision (pin i) (msg i) H (μ i)
  mass : (∑ i ∈ J,μ i)+δ=altitude d H+γ
  vanish : eval (state P) H=0
  regular : eval (state P) (pderiv 3 H)≠0

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cut (hf : ∀ i,lineX (pin i)^(μ i-j) ∣ tube (pin i) (msg i) F)
    (ht : F≠0 → altitude d F+j*d ≤ altitude d H) :
    ∃ Q : Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*aeval (perturb P Z₀) F ∧
      Slope g ((δ:ℤ)-γ+j*γ) Q ∧ (F=0 → Q=0) := by
  by_cases he : F=0
  · exact ⟨0,by rw [he,map_zero,mul_zero,mul_zero],Slope.zero _ _,fun _ => rfl⟩
  have hx (i) (hi : i ∈ J) := perturb_pass (ctx.hits i hi) (ctx.zero i hi) (hf i)
  obtain ⟨Q,hq,hQ⟩ := strip_rate ctx.inj hx (perturb_total ctx.degree ctx.reach le_rfl)
  refine ⟨Q,hq,hQ.mono ?_,fun hz => (he hz).elim⟩
  have hh := ht he
  have hs := ctx.mass
  rw [ctx.count,Nat.cast_add,mul_add]
  have hh' := Int.ofNat_le.mpr hh
  rw [Nat.cast_add,Nat.cast_mul] at hh'
  omega

end Hit
end Aster71.Sprig
end
end

/- AsterSprigNormalize71 -/
section
/-! The three normalized coefficients after factoring out every hit multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

theorem two_unit [CharP k 2130706433] {T : Type} [CommRing T] (φ : Polynomial k →+* T) :
    IsUnit (2:T) :=
  isUnit_of_dvd_unit ⟨3,by norm_num⟩ (six_unit φ)

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem low : ∃ F : Form k,cc (bundle pin J μ)*F=2*aeval (perturb P Z₀) H ∧
    Slope g ((δ:ℤ)-γ) F ∧ constantCoeff F=0 := by
  obtain ⟨F,hf,hF,_⟩ := ctx.cut (j:=0) (F:=H)
    (fun i => (ctx.contact i).divides) (fun _ => by simp)
  rw [pow_zero,map_one,one_mul] at hf
  have hx := congrArg constantCoeff hf
  rw [map_mul,constantCoeff_C,trial_origin,ctx.vanish] at hx
  have he := (mul_eq_zero.mp hx).resolve_left (bundle_monic pin J μ).ne_zero
  exact ⟨2*F,by rw [mul_left_comm,hf],by simpa using hF.twice,by rw [map_mul,he,mul_zero]⟩

theorem middle : ∃ G : Form k,cc (bundle pin J μ)*G=
    2*(cc (locator pin J)*aeval (perturb P Z₀) (pderiv 3 H)) ∧
    Slope g δ G ∧ constantCoeff G≠0 := by
  obtain ⟨G,hg,hG,_⟩ := ctx.cut (j:=1) (F:=pderiv 3 H)
    (fun i => partial_drop (ctx.contact i).divides)
    (fun hh => by rw [one_mul];exact partial_height _ hh d)
  rw [pow_one] at hg
  have hx := congrArg constantCoeff hg
  rw [map_mul,map_mul,constantCoeff_C,constantCoeff_C,trial_origin] at hx
  have he : constantCoeff G ≠0 := by
    intro hz
    rw [hz,mul_zero] at hx
    exact mul_ne_zero (locator_ne _ _) ctx.regular hx.symm
  refine ⟨2*G,by rw [mul_left_comm,hg],?_,?_⟩
  · apply hG.twice.mono
    simp
  rw [map_mul,map_ofNat]
  exact mul_ne_zero (two_unit (RingHom.id (Polynomial k))).ne_zero he

theorem high : ∃ F : Form k,cc (bundle pin J μ)*F=
    cc ((locator pin J)^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)) ∧
    Slope g ((γ:ℤ)+δ) F ∧ (Raw.index H≤5 → F=0) := by
  have hp (i : ι) : lineX (pin i)^(μ i-2) ∣ tube (pin i) (msg i) (pderiv 3 (pderiv 3 H)) := by
    have hx := partial_drop (partial_drop (ctx.contact i).divides)
    rw [Nat.sub_sub] at hx
    exact hx
  obtain ⟨F,hf,hF,he⟩ := ctx.cut hp (fun hh => second_cost hh d)
  exact ⟨F,hf,hF.mono (by push_cast;omega),fun h => he (second_zero h)⟩

end Hit
end Aster71.Sprig
end
end

/- AsterSprigScaled71 -/
section
/-! The corrected arc and the exact identity linking the normalized and unnormalized equations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

def motion (P Z₀ A : Polynomial k) : Coord → Form k := fun i => dial A (perturb P Z₀ i)

def corrected (P Z₀ A W : Polynomial k) (Q : Form k) :=
  raise (motion P Z₀ A) (cc W*Q)

theorem motion_eval (P Z₀ A : Polynomial k) (F : Form k) :
    aeval (motion P Z₀ A) F=dial A (aeval (perturb P Z₀) F) := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [aeval_C,aeval_C,algebraMap_eq,algHom_C,algebraMap_eq]
  | add F G h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | mul_X F i ih => rw [map_mul,map_mul,map_mul,ih,aeval_X,aeval_X];rfl

theorem cleared (hh : Raw.index H≤8)
    (hf : cc B*F=2*aeval (perturb P Z₀) H)
    (hg : cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
    (hr : cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
    (A : Polynomial k) (Q : Form k) :
    2*aeval (corrected P Z₀ A W Q) H =
      cc B*(dial A F+dial A G*Q+dial A R*Q^2) := by
  have h₁ := congrArg (dial A) hf
  have h₂ := congrArg (dial A) hg
  have h₃ := congrArg (dial A) hr
  simp only [map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
  rw [corrected,quadratic hh]
  simp only [motion_eval]
  rw [mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
    h₁,h₂,h₃]
  ring

theorem deep_two [CharP k 2130706433] (hf : Deep n (2*F)) : Deep n F := by
  obtain ⟨u,hu⟩ := (two_unit (cc)).exists_left_inv
  have hx := hf.left u
  rwa [←mul_assoc,hu,one_mul] at hx

end Aster71.Sprig
end
end

/- AsterSprigLift71 -/
section
/-! At each regular hit set, a polynomial chart of arbitrary finite precision exists. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

structure Lift (P Z₀ W : Polynomial k) (H : Form k) (γ g p n : ℕ)
    (A : Polynomial k) (Q : Form k) : Prop where
  ne : A≠0
  height : A.natDegree≤p
  zero : constantCoeff Q=0
  slope : Slope (g+p) (-(γ:ℤ)) Q
  depth : Deep (n+1) (aeval (corrected P Z₀ A W Q) H)

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem lift (hh : Raw.index H≤8) (he : e=1 ∧ Raw.index H≤5 ∨ e=2) (n : ℕ) :
    ∃ A Q,Lift P Z₀ (locator pin J) H γ g (e*δ) n A Q := by
  obtain ⟨F,hf,hF,hf₀⟩ := ctx.low
  obtain ⟨G,hg,hG,hg₀⟩ := ctx.middle
  obtain ⟨R,hr,hR,hr₀⟩ := ctx.high
  have he' : e=1 ∧ R=0 ∨ e=2 := he.imp_left fun h => ⟨h.1,hr₀ h.2⟩
  obtain ⟨Q,hq,hQ,h⟩ := solve hF hf₀ hG hR he' rfl n
  refine ⟨constantCoeff G^e,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
  · rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ (origin_bound hG)
  apply deep_two
  rw [cleared hh hf hg hr]
  exact h.left _

end Hit

theorem dial_tilt (hA : A.natDegree≤p) (hF : TiltBound g d F) : TiltBound (g+p) d (dial A F) := by
  simpa using slope_nat.mp (dial_rate hA (slope_nat.mpr hF) 1)

theorem motion_height (hp : P.natDegree≤d) (hz : Z₀.natDegree≤d+g)
    (ha : A.natDegree≤p) (i : Coord) : TiltBound (g+p) d (motion P Z₀ A i) :=
  dial_tilt ha (perturb_height hp hz i)

theorem Lift.height_top (hx : Lift P Z₀ W H γ g p n A Q) (hw : W.natDegree≤d+γ) :
    TiltBound (g+p) d (cc W*Q) := by
  refine slope_nat.mp ?_
  have he := (slope_nat.mpr (TiltBound.const hw (g+p))).mul hx.slope
  exact he.mono (by push_cast;omega)

theorem Lift.height_all (hx : Lift P Z₀ W H γ g p n A Q) (hp : P.natDegree≤d)
    (hz : Z₀.natDegree≤d+g) (hw : W.natDegree≤d+γ) (i : Coord) :
    TiltBound (g+p) d (corrected P Z₀ A W Q i) := by
  have ht := motion_height hp hz hx.height
  fin_cases i
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact (ht 3).add (hx.height_top hw)

end Aster71.Sprig
end
end

/- AsterSprigTrial71 -/
section
/-! Trial substitution preserves the full grid chart and the pole residue. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

theorem raise_moves {v : Coord → Form k} (hv : moves (lineX α) (cc (Polynomial.C β)) v)
    (hf : lineX α ∣ F) : moves (lineX α) (cc (Polynomial.C β)) (raise v F) := by
  have he : Contact.defect (lineX α) (cc (Polynomial.C β)) (raise v F)=
      Contact.defect (lineX α) (cc (Polynomial.C β)) v-(lineX α)^3*F := by
    simp only [Contact.defect,raise,Matrix.cons_val]
    ring
  rw [moves,he]
  refine dvd_sub hv ?_
  rw [pow_succ]
  exact mul_dvd_mul_left _ hf

theorem motion_moves (hp : P.eval α=β) (hz : Z₀.eval α=0) (A : Polynomial k) :
    moves (lineX α) (cc (Polynomial.C β)) (motion P Z₀ A) := by
  have hh := (perturb_moves hp hz).map (dial A).toRingHom
  change moves (dial A (lineX α)) (dial A (cc (Polynomial.C β))) (motion P Z₀ A) at hh
  rwa [lineX,algHom_C,algHom_C,algebraMap_eq] at hh

theorem corrected_moves (hp : P.eval α=β) (hz : Z₀.eval α=0)
    (hw : localX α ∣ W) (A : Polynomial k) (Q : Form k) :
    moves (lineX α) (cc (Polynomial.C β)) (corrected P Z₀ A W Q) :=
  raise_moves (motion_moves hp hz A) (dvd_mul_of_dvd_left (map_dvd cc hw) _)

theorem corrected_pole (hd : D ∣ Z₀) (P A W : Polynomial k) (Q : Form k) :
    cc D ∣ corrected P Z₀ A W Q 0-cc P := by
  change cc D ∣ dial A (perturb P Z₀ 0)-cc P
  rw [perturb,Pi.add_apply,arc_eq]
  change cc D ∣ dial A (cc P+xx 0*cc Z₀)-cc P
  rw [map_add,map_mul,algHom_C,algHom_C,algebraMap_eq,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (map_dvd cc hd) _

theorem trial_total {v : Coord → Form k} (ht : ∀ i,TiltBound g d (v i))
    (hf : altitude d F ≤ h) : TiltBound g h (aeval v F) := by
  rw [F.as_sum,map_sum]
  refine TiltBound.sum fun x hx => ?_
  have he := altitude_iff.mp hf x hx
  rw [deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
  rw [mono_eq]
  simp only [map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
  exact (((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
    ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Aster71.Sprig
end
end

/- AsterSprigCoefficient71 -/
section
/-! Actual corrected coefficients inherit all local divisibilities and the reduced height at infinity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

theorem trial_eq (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n) (G : Form k) :
    (aeval v₀ (F-H*G)).coeff x=(aeval v₀ F).coeff x := by
  rw [map_sub,map_mul,MvPolynomial.coeff_sub,
    deep_iff.mp (hh.right _) _ (Nat.lt_succ_of_le hx),sub_zero]

theorem trial_congruent (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (he : H ∣ F-G) : (aeval v₀ F).coeff x=(aeval v₀ G).coeff x := by
  obtain ⟨Q,hQ⟩ := he
  rw [←trial_eq (F:=F) hh hx Q,←hQ,sub_sub_cancel]

theorem trial_height (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (ht : ∀ i,TiltBound g d (v₀ i)) (hp : T ∈ retain H l a w d b r)
    (z : k) (i : ℕ) (he : (aeval v₀ (atLabel z i T)).coeff x ≠ 0) :
    ((aeval v₀ (atLabel z i T)).coeff x).natDegree+r < b+g*x.degree := by
  obtain ⟨A,hA,G,hG,hd⟩ := label_height hp z i
  have hg := trial_congruent hh hx hd
  rw [map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hg
  have hG' : G≠0 := fun hz => mul_ne_zero hA he (hg.trans (by rw [hz,map_zero];rfl))
  obtain ⟨y,hy⟩ := support_nonempty.mpr hG'
  have hp' := (Nat.zero_le _).trans_lt (phys_mem.mp hG _ hy).2
  have hh' := ((physical_iff hp').mp hG).2
  have hh₁ := trial_total ht (F:=G) le_rfl x
  rw [←hg,Polynomial.natDegree_mul hA he] at hh₁
  omega

theorem trial_grid [CharP k 2130706433] (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (hv : moves (lineX α) (cc (Polynomial.C β)) v₀)
    (hf : lineX α^m ∣ tube α β (F-H*G)) :
    localX α^m ∣ (aeval v₀ F).coeff x := by
  rw [←trial_eq (F:=F) hh hx G]
  have hd : lineX α^m ∣ aeval v₀ (F-H*G) := hv.passes cc hf
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hd
  exact hd x

theorem trial_pole (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (hc : IsCoprime D A) (hd : cc D^m ∣ aeval v₀ (cc (A^l)*F-H*G)) :
    D^m ∣ (aeval v₀ F).coeff x := by
  rw [←map_pow,C_dvd_iff_dvd_coeff] at hd
  have hu := hd x
  rw [trial_eq hh hx,map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hu
  exact hc.pow_left.pow_right.dvd_of_dvd_mul_left hu

end Aster71.Sprig
end
end

/- AsterSprigZero71 -/
section
/-! Direct root counting with the label loss and the separant slack included. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

theorem trial_roots (hd : D≠0) (hi : Function.Injective pin)
    (hs : ∀ i ∈ J,IsCoprime D (localX (pin i))) (hp : P≠0)
    (hh : ∀ i ∈ J,localX (pin i)^(μ i) ∣ P) (hr : D^m ∣ P) :
    D.natDegree*m+(∑ i ∈ J,μ i)≤P.natDegree := by
  have hc : IsCoprime D (bundle pin J μ) :=
    IsCoprime.prod_right fun i hi => (hs i hi).pow_right
  have he := hc.pow_left.mul_dvd hr (bundle_dvd hi hh)
  have ht := Polynomial.natDegree_le_of_dvd he hp
  rwa [Polynomial.natDegree_mul (pow_ne_zero _ hd) (bundle_monic ..).ne_zero,
    Polynomial.natDegree_pow,mul_comm m,bundle_degree] at ht

theorem root_credit (L δ γ u N h b s x y : ℕ)
    (hs : s+δ=L+γ) (hb : b+e*(L+γ)=m*N+h*a)
    (hv : m*N ≤ y+e*s) (hf : h*(a-i)+y≤x)
    (ht : x+r<b+(g+u*δ)*j) (hj : g*j+h*i≤r) (hi : u*j≤e) : False := by
  rw [←hs,mul_add] at hb
  rw [add_mul,mul_right_comm u] at ht
  have h₁ := Nat.mul_le_mul_right δ hi
  have h₂ : h*a≤h*(a-i)+h*i := by
    rw [←mul_add]
    exact Nat.mul_le_mul_left h (by omega)
  omega

theorem pole_dvd (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hv : cc D ∣ v₀ 0-cc P)
    (hp : T ∈ archive pin msg μ H D (S.swap l) l a w d b) (i : ℕ) :
    D^(a-i) ∣ (aeval v₀ (atLabel z i T)).coeff x := by
  have he : (aeval v₀).toRingHom (cc D) ∣
      (aeval v₀).toRingHom (xx 0)-(aeval v₀).toRingHom (cc P) := by
    simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algebraMap_eq,aeval_X]
      using hv
  obtain ⟨G,hG⟩ := label_pole hr he hp i
  apply trial_pole (G:=G) (l:=l) hh hx hc
  change (aeval v₀ (cc D))^(a-i) ∣ aeval v₀ _ at hG
  rwa [aeval_C,algebraMap_eq] at hG

end Aster71.Sprig
end
end

/- AsterSprigVanish71 -/
section
/-! Counting trial roots forces every coefficient in the indicated weighted triangle to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hp.2 z i he
  have hg := label_grid hp.1 z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*μ j) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  exact root_credit _ _ _ _ _ _ _ _ _ _ ctx.mass hb (sum_shortfall J μ e m)
    (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂

end Hit
end Aster71.Sprig
end
end

/- AsterSprigArrange71 -/
section
/-! Invert the scaled motion on the uncorrected chart, carrying vanishing to ordinary sample order. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Z₀ : Polynomial k} {y₀ y₁ : Coord → MvPolynomial Coord E}
  {ψ : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
  {u₀ : MvPolynomial Coord E} {Φ : Type} [Field Φ]
  {φ : MvPolynomial Coord E →+* Φ}

theorem reverse_dial (hy : ∀ i,CE (ν A)*y₁ i=y₀ i) (F : Form k) :
    aeval y₁ (toE (dial A F))=aeval y₀ (toE F) := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [algHom_C,algebraMap_eq,map_C,aeval_C,aeval_C]
  | add F G h₁ h₂ => simp only [map_add,h₁,h₂]
  | mul_X F i ih =>
    simp only [map_mul,ih,dial_var,map_C,map_X,aeval_C,algebraMap_eq,aeval_X,hy]

theorem reverse_motion [CharP k 2130706433] (hz : Z₀ ≠ 0) (ha : A ≠ 0) (P : Polynomial k) :
    ∃ ψ : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E,
      (∀ n F,Deep n F → ψ (toE F) ∈ thick (point E P) n) ∧
      (∀ i,ψ (toE (motion P Z₀ A i))=XE i) := by
  obtain ⟨y,hy,he⟩ := Contact.inverse (E:=E) hz
  let t (i : Coord) := CE (ν A)⁻¹*y i
  have hu (i) : CE (ν A)*t i=y i := by
    have h : ν A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ha
    rw [show t i=_ from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,one_mul]
  refine ⟨(around (-point E P)).comp (aeval t),?_,?_⟩
  · intro n F hf
    change around (point E P) (around (-point E P) (aeval t (toE F))) ∈ idealOfVars Coord E ^ n
    rw [around_around]
    refine map_origin (F:=aeval t)
      (fun i => by rw [aeval_X];exact Ideal.mul_mem_left _ _ (hy i)) ?_
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_map,deep_iff.mp hf x hx,map_zero]
  intro i
  rw [AlgHom.comp_apply,motion,reverse_dial hu]
  have hi := Contact.arrange (P:=P) y he (xx i)
  rw [aeval_X,map_X] at hi
  rw [hi]
  simpa using around_around (-point E P) (XE i)

end Aster71.Sprig
end
end

end
end UnitArc025

section UnitCroppedInterpolation
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def stripC (a w z r : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x<r)

def tailBoxC (E : Type) [Field E] (a w z r : ℕ) :=
  restrictSupport E (↑(stripC a w z r) : Set Shape)

theorem strip_memC : x∈stripC a w z r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ Banner.tail x<r := by
  rw [stripC,mem_filter,entry,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z r ↔ ∀ x∈F.support,x∈stripC a w z r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z : ℕ) : Monotone (tailBoxC E a w z) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ endWeight F≤z ∧ width F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scale y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_⟩
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    rw [width,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2
  rintro ⟨ha,hw,hz,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
    (highest scale F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z r : ℕ) :
    finrank E (tailBoxC E a w z r)=(stripC a w z r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (r-width H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z r : ℕ) :=
  (tailBoxC E a w z r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailC H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,width,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,width,endWeight] at ht hu ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : tailBoxC E a w z r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (r-width H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q t : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x+q=t)

theorem row_splitC (a w z q t : ℕ) :
    (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card := by
  have he : stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w z <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    Monotone (tailViewC φ a w z) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    tailViewC φ a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-2) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementC a w z H.totalDegree (idx H) (width H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (width H) t).card≤(rowC a w z 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz (t+1)
  have he := row_splitC a w z 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z t : ℕ) :=
  Banner.palette l (tailViewC φ a w z t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) :
    Monotone (roofC φ l a w z) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) : roofC φ l a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementC a w z H.totalDegree (idx H) (width H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

theorem base_top (H : Form k) : endWeight (toE H) = endWeight H := by
  unfold endWeight weightedTotalDegree
  rw [base_support]

theorem top_width (ht : endWeight H = 2) (hu : Raw.index H = 6) :
    Banner.width (toE H) = 6 := by
  have hv : Banner.width (toE H) ≤ 6 := (width_bound _).trans ((Raw.base_index _).le.trans hu.le)
  apply le_antisymm hv
  have he : endWeight (toE H) = 2 := (base_top H).trans ht
  by_contra! hw
  have hu' : endWeight (toE H) ≤ 1 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hh : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [tail_eq] at hh
    omega
  omega

theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rackC k l a w z) :
    Banner.project k φ P ∈ roofC φ l a w z (w+1) := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memC.mpr ⟨ha,hw,hz,by rw [tail_eq];rw [ord_eq] at hw;omega⟩

theorem widen_roof (φ : MvPolynomial Coord E →ₐ[E] L) :
    roofC φ l a w z t ≤ roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine tail_mem.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,ht⟩ := strip_memC.mp (tail_memC.mp hF _ hx)
  exact strip_mem.mpr ⟨hd,hw,ht⟩

structure Funded (b u L h l a w z m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z m e δ
  large : Fits a w z
  small : Fits (a-b) (w-u) (z-2)
  labels : a≤l
  whole : L≤limitAt (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e+96*131071
  extra : debitC l a w z b u (limitAt (131071+h) L m e) h δ c +
    (l+1)*Banner.sliverAmt a b w u (limitAt (131071+h) L m e) L <
    creditC l a w z b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : endWeight H = 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := clipped_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ endWeight H≤2 from ⟨le_rfl,le_rfl,hZ.le⟩)
  have h₁ := archive_surplusC hh hD hM.large hM.small hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ store_le
    (roof_startC φ l a w z) (roof_monoC φ l a w z)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl phys_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Clipped
end
end
end UnitCroppedInterpolation

section UnitBendStrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def scaleLin (i : Coord) := i.val-1

def tailLin (x : Shape) := Finsupp.weight scaleLin x

theorem tail_eqLin (x : Shape) : tailLin x=x 2+2*x 3 := by
  rw [tailLin,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,scaleLin]
  omega

def widthLin (F : MvPolynomial Coord E) := weightedTotalDegree scaleLin F

def stripLin (a w r : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x<r)

def tailBoxLin (E : Type) [Field E] (a w r : ℕ) :=
  restrictSupport E (↑(stripLin a w r) : Set Shape)

theorem strip_memLin : x∈stripLin a w r ↔ x.degree≤a ∧ ord x≤w ∧ tailLin x<r := by
  rw [stripLin,mem_filter,entry,ord_eq]
  omega

theorem tail_memLin : F∈tailBoxLin E a w r ↔ ∀ x∈F.support,x∈stripLin a w r :=
  mem_restrictSupport_iff E

theorem tail_monoLin (a w : ℕ) : Monotone (tailBoxLin E a w) := by
  intro r s hrs F hF
  refine tail_memLin.mpr fun x hx => ?_
  obtain ⟨hx,hh,ht⟩ := strip_memLin.mp (tail_memLin.mp hF x hx)
  exact strip_memLin.mpr ⟨hx,hh,ht.trans_le hrs⟩

theorem tail_iffLin (hn : F≠0) : F∈tailBoxLin E a w r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ widthLin F<r := by
  rw [tail_memLin]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).2.1,?_⟩
    rw [widthLin,weightedTotalDegree,hg]
    exact (strip_memLin.mp (h x hx)).2.2
  rintro ⟨ha,hw,hr⟩ x hx
  exact strip_memLin.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest scaleLin F _ hx).trans_lt hr⟩

instance tail_finite_spaceLin : Module.Finite E (tailBoxLin E a w r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeLin (E : Type) [Field E] (a w r : ℕ) :
    finrank E (tailBoxLin E a w r)=(stripLin a w r).card := by
  rw [tailBoxLin,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailLin (H : MvPolynomial Coord E) (a w r : ℕ) :=
  tailBoxLin E (a-H.totalDegree) (w-idx H) (r-widthLin H)

def tailViewLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w r : ℕ) :=
  (tailBoxLin E a w r).map φ.toLinearMap

instance view_finiteLin : Module.Finite E (tailViewLin φ a w r) := by
  unfold tailViewLin
  infer_instance

theorem tail_productLin (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) :
    H*F ∈ tailBoxLin E a w r ↔ F ∈ residualTailLin H a w r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffLin (mul_ne_zero hh he),residualTailLin,tail_iffLin he,totalDegree_mul_of_isDomain hh he,
    idx,widthLin,weight_mul _ hh he,weight_mul _ hh he]
  unfold idx widthLin at *
  omega

theorem tail_kernelLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : tailBoxLin E a w r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailLin H a w r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxLin E a w r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productLin hh hb hu).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productLin hh hb hu).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : finrank E (tailViewLin φ a w r)+(stripLin (a-H.totalDegree) (w-idx H) (r-widthLin H)).card =
      (stripLin a w r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxLin E a w r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelLin hp hh hb hu,inj_map_dim _ hx,
    residualTailLin,tail_sizeLin,tail_sizeLin] at hg
  exact hg

end Aster71.Banner
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowLin (a w q t : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x+q=t)

theorem row_splitLin (a w q t : ℕ) :
    (stripLin a w (t+1-q)).card=(stripLin a w (t-q)).card+(rowLin a w q t).card := by
  have he : stripLin a w (t+1-q)=stripLin a w (t-q) ∪ rowLin a w q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w w <;> simp [rowLin,stripLin,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    Monotone (tailViewLin φ a w) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoLin a w hrs)

theorem view_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    tailViewLin φ a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffLin he).mp hF).2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementLin (a w b u q t : ℕ) := (rowLin a w 0 t).card-(rowLin (a-b) (w-u) q t).card

theorem view_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (t : ℕ) :
    finrank E (tailViewLin φ a w (t+1)) = finrank E (tailViewLin φ a w t)+
      incrementLin a w H.totalDegree (idx H) (widthLin H) t ∧
    (rowLin (a-H.totalDegree) (w-idx H) (widthLin H) t).card≤(rowLin a w 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoLin φ a w (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumLin hp hh hb hu t
  have h₂ := tail_rank_sumLin hp hh hb hu (t+1)
  have he := row_splitLin a w 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitLin,he] at h₂
  unfold incrementLin
  omega

def roofLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w t : ℕ) :=
  palette l (tailViewLin φ a w t)

theorem roof_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) :
    Monotone (roofLin φ l a w) := fun _ _ ht => palette_mono le_rfl (view_monoLin φ a w ht)

theorem roof_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) : roofLin φ l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofLin,view_startLin] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteLin : Module.Finite E (roofLin φ l a w t) := palette_finite

theorem roof_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (l t : ℕ) :
    finrank E (roofLin φ l a w (t+1)) = finrank E (roofLin φ l a w t)+
      (l+1)*incrementLin a w H.totalDegree (idx H) (widthLin H) t := by
  rw [roofLin,roofLin,palette_dim,palette_dim,(view_incrementLin hp hh hb hu t).1,mul_add]

end Aster71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

theorem project_capLin (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rack k l a w) :
    project k φ P ∈ roofLin φ l a w (w+1) := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memLin.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memLin.mpr ⟨ha,hw,by rw [tail_eqLin];rw [ord_eq] at hw;omega⟩

end Aster71.Banner
end
end
end UnitBendStrip

section UnitBendRows
set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.LinearRows
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w t : ℕ) := (sheets w).filter (fun x => x.2.1+2*x.2.2.1=t)

theorem slices (a w q t : ℕ) :
    (Banner.rowLin a w q t).card =
      if q≤t then ∑ x ∈ tails w (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tailLin x+q=t then 1 else 0
    have he : (Banner.rowLin a w q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      simp [f,Banner.rowLin]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if c+2*d+q=t then 1 else 0) =
      (if c+2*d=t-q then a+1-(b+c+d) else 0)
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he


def length (w t : ℕ) := min (t/2+1) (w+t/2+1-2*t)
def rem (w t : ℕ) := w+t/2-2*t
def cut (t : ℕ) := t-t/2
def plot (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t-2*(t/2-x.1),t/2-x.1,rem w t-x.1-x.2)
theorem tails_mem : (b,c,d,s) ∈ tails w t ↔ b+2*c+3*d+s=w ∧ c+2*d=t := by
  rw [tails,mem_filter,sheet_mem]
theorem slices_sum (a w t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x) =
      ∑ i ∈ range (length w t), ∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => plot w t x) (fun y _ => ⟨t/2-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length,rem] at hij
    rw [plot,tails_mem]
    simp only [rem];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_sigma,mem_range,length,rem];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change (⟨t/2-(t/2-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show t/2-(t/2-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [plot,rem,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change a+1-(j+cut t+i)=a+1-(j+(t-2*(t/2-i))+(t/2-i))
    unfold cut;omega

def integrated (z h n : ℤ) :=
  6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol (a w t : ℕ) :=
  (integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) (length w t)/12).toNat
theorem families (ha : w≤a) (hn : n≤length w t) :
    12*((∑ i ∈ range n,∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)):ℕ):ℤ) =
      integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hn' := hn
    unfold length at hn'
    have hm : rem w t + cut t ≤ a := by unfold rem cut;omega
    have hr : n≤rem w t := by unfold rem;omega
    have hf : 2*∑ j ∈ range (rem w t-n+1),(a+1-(j+cut t+n)) =
        (rem w t-n+1)*(2*(a-cut t)+2-rem w t-n) := by
      refine descending fun j hj => ?_
      omega
    have hg := congrArg (fun y : ℕ => (y:ℤ)) hf
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hr,Nat.cast_sub (by omega : n≤2*(a-cut t)+2-rem w t),
      Nat.cast_sub (by omega : rem w t≤2*(a-cut t)+2)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 6*hg

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x)=vol a w t := by
  rw [slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]

def count (a w b u q t : ℕ) :=
  vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    Banner.incrementLin a w b u q t=count a w b u q t := by
  rw [Banner.incrementLin,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]
end Aster71.LinearRows
end
end
end UnitBendRows
