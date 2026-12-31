import ProximityPrize.SubmissionLower.FS16FastScalar21
set_option Elab.async false

/- Arc025 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option linter.all false
set_option Elab.async false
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
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerInterpolate71 -/
section
/-! The complete dimension comparison for grid and translated-pole interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debit l a w b u (limitAt (131071+h) L m e) h δ c <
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

end FS16Aster71.Banner
end
end

/- AsterBannerAt71 -/
section
/-! An evaluated label coefficient inherits physical height, all grid contacts, and its rationally reduced height. -/
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterSprigBound71 -/
section
/-! Signed degree bounds permit a negative offset after dividing by the hit locator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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
end FS16Aster71.Sprig
end
end

/- AsterSprigCorrection71 -/
section
/-! Finite polynomial correction for an implicit equation with normalized linear term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigDial71 -/
section
/-! Scale the perturbation parameters by a power of the normalized separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigRate71 -/
section
/-! The normalization saves exactly one separant on the linear term and e on the constant term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigTaylor71 -/
section
/-! An exact second-order Taylor identity in the highest derivative. Twice the expression avoids divisions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigBundle71 -/
section
/-! A single polynomial recording all local contact orders at the designated hits. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigHit71 -/
section
/-! Regular hit data and the constant term of the perturbed physical substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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
end FS16Aster71.Sprig
end
end

/- AsterSprigNormalize71 -/
section
/-! The three normalized coefficients after factoring out every hit multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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
end FS16Aster71.Sprig
end
end

/- AsterSprigScaled71 -/
section
/-! The corrected arc and the exact identity linking the normalized and unnormalized equations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigLift71 -/
section
/-! At each regular hit set, a polynomial chart of arbitrary finite precision exists. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigTrial71 -/
section
/-! Trial substitution preserves the full grid chart and the pole residue. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigCoefficient71 -/
section
/-! Actual corrected coefficients inherit all local divisibilities and the reduced height at infinity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigZero71 -/
section
/-! Direct root counting with the label loss and the separant slack included. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

/- AsterSprigVanish71 -/
section
/-! Counting trial roots forces every coefficient in the indicated weighted triangle to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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
end FS16Aster71.Sprig
end
end

/- AsterSprigArrange71 -/
section
/-! Invert the scaled motion on the uncorrected chart, carrying vanishing to ordinary sample order. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Sprig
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

end FS16Aster71.Sprig
end
end

end
end

/- BevelSieve -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree DoubleCut.tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

def topSlope {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree slope F

theorem slope_mul (hf : F≠0) (hg : G≠0) : topSlope (F*G)=topSlope F+topSlope G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topSlope (φ T) = topSlope T := by
    unfold topSlope weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topSlope,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topSlope F≤L₀ := by
  rw [caps,DoubleCut.caps,Clipped.clipped_box,topPair,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem index_caps (H : Form k) :
    Clipped.endWeight H ≤ Raw.index H ∧ topPair H ≤ Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [DoubleCut.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega

theorem slope_range (H : Form k) : H.totalDegree ≤ topSlope H ∧
    topSlope H ≤ H.totalDegree+Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    have he : Finsupp.weight slope x ≤ topSlope H := Finset.le_sup (f:=fun x : Shape => Finsupp.weight slope x) hx
    rw [slope_eq] at he
    change x.degree ≤ topSlope H
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [slope_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have ht : x.degree ≤ H.totalDegree := le_totalDegree hx
    rw [ord_eq] at he
    omega

def multipleC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))



end FS16Aster71.Bevel
end
end
end

/- UpperCut -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace FS16Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.FS16Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Above degree t, keep only terms with at most q factors in the last three coordinates. -/
def supportSet (a w t q : ℕ) := (entries a w w).filter fun x =>
  x.degree ≤ t ∨ x 1+x 2+x 3 ≤ q

def skipped (a w t q : ℕ) := entries a w w \ supportSet a w t q

theorem skipped_iff : x ∈ skipped a w t q ↔
    x.degree ≤ a ∧ ord x ≤ w ∧ t < x.degree ∧ q < x 1+x 2+x 3 := by
  simp only [skipped,mem_sdiff,supportSet,mem_filter,entry,ord_eq]
  omega

/-- Compress the unused index into the third coordinate, keeping the remainder separately.
The weight of the new vector is strictly below the drop in the cap. -/
def pack (w : ℕ) (x : Shape) : ℕ × Shape :=
  let s := w - ord x
  (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))

theorem pack_degree (hx : x ∈ skipped a w t q) (hw : w ≤ t) :
    (pack w x).2.degree = x.degree := by
  obtain ⟨_,_,ht,_⟩ := skipped_iff.mp hx
  have hs : x 2+x 3+(w-ord x)/3 ≤ x.degree := by rw [deg_eq,ord_eq] at *;omega
  rw [deg_eq]
  change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
  omega

theorem pack_injective (hw : w ≤ t) :
    Set.InjOn (pack w) ↑(skipped a w t q) := by
  intro x hx y hy he
  have hd : x.degree=y.degree := (pack_degree hx hw).symm.trans
    ((congrArg (fun p : ℕ × Shape => p.2.degree) he).trans (pack_degree hy hw))
  have h₀ : (w-ord x)%3=(w-ord y)%3 := congrArg Prod.fst he
  have h₁ : x 2=y 2 := congrArg (fun p : ℕ × Shape => p.2 1) he
  have h₂ : x 3=y 3 := congrArg (fun p : ℕ × Shape => p.2 2) he
  have h₃ : (w-ord x)/3=(w-ord y)/3 := congrArg (fun p : ℕ × Shape => p.2 3) he
  have h₄ := (skipped_iff.mp hx).2.1
  have h₅ := (skipped_iff.mp hy).2.1
  simp only [deg_eq,ord_eq] at h₀ h₃ h₄ h₅ hd
  ext j
  fin_cases j
  · change x 0=y 0
    omega
  · change x 1=y 1
    omega
  · exact h₁
  · exact h₂

theorem pack_subset (hw : w ≤ t) (hv : q+v+1=w) :
    (skipped a w t q).image (pack w) ⊆ range 3 ×ˢ (entries a v v \ entries t v v) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [mem_product,mem_range,mem_sdiff,entry,entry,pack_degree hx hw,ord_eq]
  obtain ⟨ha,ho,ht,hq⟩ := skipped_iff.mp hx
  change (w-ord x)%3 < 3 ∧ (x.degree ≤ a ∧ x 2+2*x 3+3*((w-ord x)/3) ≤ v ∧
    (w-ord x)/3 ≤ v) ∧ ¬(x.degree ≤ t ∧ _)
  rw [ord_eq] at *
  omega

theorem lost_bound (hw : w ≤ t) (ht : t ≤ a) (hv : q+v+1=w) (d n : ℕ) :
    (∑ x ∈ skipped a w t q, (n-d*x.degree)) + 3*columns t v v d n ≤
      3*columns a v v d n := by
  let fee : ℕ × Shape → ℕ := fun z => n-d*z.2.degree
  have h := sum_le_sum_of_subset_of_nonneg (f:=fee)
    (pack_subset (a:=a) hw hv) (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (pack_injective hw),sum_product] at h
  have he : (∑ x ∈ skipped a w t q, fee (pack w x)) =
      ∑ x ∈ skipped a w t q, (n-d*x.degree) :=
    sum_congr rfl fun x hx => by simp only [fee,pack_degree hx hw]
  rw [he] at h
  simp only [fee,sum_const,card_range,smul_eq_mul] at h
  refine (Nat.add_le_add_right h _).trans_eq ?_
  have hi : entries t v v ⊆ entries a v v := fun x hx =>
    entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
  rw [columns,columns,←Nat.mul_add,sum_sdiff hi]

end FS16Aster71.Contact.UpperCut
end
end

/- ScalarLongReserve -/
set_option linter.all false
section
-- MidSum

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace FS16Aster71.Contact.ScalarLongCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 23600) (hj : j < y) :
    (∑ s ∈ range (30000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((30000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 23600) (hr : 24847 ≤ r) (hr' : r ≤ 45000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 1902 then 20814 else
  if i < 3920 then 18852 else
  if i < 6082 then 16758 else
  if i < 8433 then 14496 else
  if i < 11047 then 12004 else
  if i < 14065 then 9165 else 5674

theorem notch_hi (i : ℕ) : notch i ≤ 23600 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((24847+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (24847+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*18698897990438665334 ≤ ∑ i ∈ range 17857,gainRow i := by
  have step0 := add_band 0 1902 20814 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 1902 2018 18852 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 3920 2162 16758 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 6082 2351 14496 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 8433 2614 12004 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 11047 3018 9165 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 14065 3792 5674 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 17857 = 14065+3792 by decide, step6,
      show 14065 = 11047+3018 by decide, step5,
      show 11047 = 8433+2614 by decide, step4,
      show 8433 = 6082+2351 by decide, step3,
      show 6082 = 3920+2162 by decide, step2,
      show 3920 = 1902+2018 by decide, step1,
      show 1902 = 0+1902 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (18698897990438665334:ℤ) ≤
      ∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
        ((release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 17857) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=24847+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end FS16Aster71.Contact.ScalarLongCut
end
end

/- ScalarLongPoint -/
set_option linter.all false
section
-- MidCost


set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section MidCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace FS16Aster71.Contact.ScalarLongCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.FS16Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 148213 63000 63000
def headroom (n g : ℕ) := n ≤ 130356 ∨ g ≤ 63000-notch (148213-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 63000 63000 110060 x
def newFee (x : Shape) :=
  if x.degree ≤ 130356 then old x else
  max (old x) (110060-(x 0+3*(63000-notch (148213-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 110060-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 17857).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)

def point (i j d s : ℕ) : Shape :=
  vec (85213-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨148213-x.degree,x 2+2*x 3,x 3,63000-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 17857 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (30000-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (point i j d s).degree = 148213-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 85213-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=148213-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨148213-(148213-i),j-2*d+2*d,d,63000-(63000-s)⟩ : Tag) = _
  rw [show 148213-(148213-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 63000
  omega

theorem covered (hx : x ∈ allBox) (ht : 130356 < x.degree)
    (hj : x 2+2*x 3 < notch (148213-x.degree)) (hs : 63000-ord x < 30000-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (148213-x.degree)
  rw [allBox] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp hx
  refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
  simp only [fromPoint,toPoint,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ht ha
  rw [ord_eq] at hs hw

  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem off_grid (hx : x ∈ allBox) (hz : x ∉ gridSet.image toPoint) :
    0 ≤ diff x := by
  have ho := full_cost x
  have hw := (entry.mp (show x ∈ entries 148213 63000 63000 by rwa [allBox] at hx)).2.1
  rw [diff,paid]
  split
  · rename_i hk
    rw [kept] at hk
    obtain ⟨_,hg⟩ := mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h := fun h₁ h₂ => hz (covered hx (by omega) h₁ h₂)
    have hn := notch_hi (148213-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (148213-x.degree)
    · have hs : 30000-(x 2+2*x 3) ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=85213-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 148213-(148213-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬148213-i ≤ 130356)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (18698897990438665334:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (30000-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    18698897990438665334 + ∑ x ∈ kept, newFee x ≤ cost 148213 63000 63000 110060 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 148213 63000 63000 110060 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end FS16Aster71.Contact.ScalarLongCut
end
end MidCost

section MidBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace FS16Aster71.Contact.ScalarLongCut
open FS16Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.FS16Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def offset (n : ℕ) := if n ≤ 130356 then 0 else n-(63000-notch (148213-n))
def tiles := kept

theorem tile : x ∈ tiles ↔ x.degree ≤ 148213 ∧ ord x ≤ 63000 ∧
    x 3 ≤ 63000 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 148213) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 63000 → d ≤ 63000 →
      h < Tickets.fee 63000 63000 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 130356 ∨ i = q-(63000-notch (148213-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 148213 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 148213 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 148213) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 148213) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 148213) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 148213-(a+b+c+d) ≤ 148213-(i+b+c+d) by omega)) 63000)))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 148213 63000 63000 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  rw [tiles,kept,allBox] at ha
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 148213 63000 63000 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 148213 63000 63000 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)


/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 110060 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega

theorem saving : bill 110060 + 18698897990438665334 ≤ cost 148213 63000 63000 110060 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop

theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 148213 63000 63000 d n + 3*columns 146311 20813 20813 d n +
      3*columns 144293 18851 18851 d n +
      3*columns 142131 16757 16757 d n +
      3*columns 139780 14495 14495 d n +
      3*columns 137166 12003 12003 d n +
      3*columns 134148 9164 9164 d n +
      3*columns 130356 5673 5673 d n +
      Fintype.card ι * 18698897990438665334 ≤
    3*columns 148213 20813 20813 d n +
      3*columns 146311 18851 18851 d n +
      3*columns 144293 16757 16757 d n +
      3*columns 142131 14495 14495 d n +
      3*columns 139780 12003 12003 d n +
      3*columns 137166 9164 9164 d n +
      3*columns 134148 5673 5673 d n +
      Fintype.card ι * cost 148213 63000 63000 110060 +
      finrank k (vault pin msg 110060 148213 63000 63000 d n) := by
  have he := estimate pin msg 110060 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 63000 ≤ 146311) (by decide : 146311 ≤ 148213)
    (by decide : 42186+20813+1=63000) d n
  have hl1 := lost_bound (by decide : 63000 ≤ 144293) (by decide : 144293 ≤ 146311)
    (by decide : 44148+18851+1=63000) d n
  have hl2 := lost_bound (by decide : 63000 ≤ 142131) (by decide : 142131 ≤ 144293)
    (by decide : 46242+16757+1=63000) d n
  have hl3 := lost_bound (by decide : 63000 ≤ 139780) (by decide : 139780 ≤ 142131)
    (by decide : 48504+14495+1=63000) d n
  have hl4 := lost_bound (by decide : 63000 ≤ 137166) (by decide : 137166 ≤ 139780)
    (by decide : 50996+12003+1=63000) d n
  have hl5 := lost_bound (by decide : 63000 ≤ 134148) (by decide : 134148 ≤ 137166)
    (by decide : 53835+9164+1=63000) d n
  have hl6 := lost_bound (by decide : 63000 ≤ 130356) (by decide : 130356 ≤ 134148)
    (by decide : 57326+5673+1=63000) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 148213 63000 63000 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 148213 63000 146311 42186 ∪
      skipped 146311 63000 144293 44148 ∪
      skipped 144293 63000 142131 46242 ∪
      skipped 142131 63000 139780 48504 ∪
      skipped 139780 63000 137166 50996 ∪
      skipped 137166 63000 134148 53835 ∪
      skipped 134148 63000 130356 57326 := by
    intro x h
    rw [kept,mem_sdiff,mem_filter] at h
    obtain ⟨h,h'⟩ := h
    have hn : ¬headroom x.degree (x 1+x 2+x 3) := fun g => h' ⟨h,g⟩
    rw [allBox,entry] at h
    simp only [mem_union,skipped_iff]
    unfold headroom notch at hn
    split_ifs at hn <;> omega
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun x => n-d*x.degree)
    hu (fun _ _ _ => Nat.zero_le _)
  have sum_union_le (A B : Finset Shape) (f : Shape → ℕ) :
      ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    rw [← Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
    exact Nat.le_add_right ..
  have hm1 := sum_union_le (skipped 148213 63000 146311 42186)
    (skipped 146311 63000 144293 44148) (fun x => n-d*x.degree)
  have hm2 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148)
    (skipped 144293 63000 142131 46242) (fun x => n-d*x.degree)
  have hm3 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242)
    (skipped 142131 63000 139780 48504) (fun x => n-d*x.degree)
  have hm4 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504)
    (skipped 139780 63000 137166 50996) (fun x => n-d*x.degree)
  have hm5 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996)
    (skipped 137166 63000 134148 53835) (fun x => n-d*x.degree)
  have hm6 := sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996 ∪ skipped 137166 63000 134148 53835)
    (skipped 134148 63000 130356 57326) (fun x => n-d*x.degree)
  omega

end FS16Aster71.Contact.ScalarLongCut
end
end MidBridge
end
