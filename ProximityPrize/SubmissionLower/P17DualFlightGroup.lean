import ProximityPrize.SubmissionLower.P16CliffWindow
import ProximityPrize.SubmissionLower.P17Vale6x11Group

section PartP16DualFlight
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

variable [Fintype ι] {δ L Ht : ℕ}
variable {levels dues : ι → ℕ}
theorem varying_reserve [CharP k 2130706433] (h : ∀ i,Flight ⟨0,0,0⟩ 0 H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (levels i) e (dues i) L Ht)
    (bal : ∑ i,dues i ≤ 262144*δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ J₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt (levels i) e 0 (μ i)) H a w z q₀ J₀ L₀ d n) := by
  choose A U θ ha hu hθ ht₀ hhigh hfee using fun i => (h i).localFee (μ i) (contact_bound hH (hp i).divides)
  let f (i : ι) := modTestC H (pin i) (msg i) (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
  let T (i : ι) := Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
    (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ J₀ L₀ d n)
    (W:=reserveC pin msg (fun i => payAt (levels i) e 0 (μ i)) H a w z q₀ J₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  have hf (i : ι) : finrank k ((stock k a w z q₀ J₀ L₀ d n).map (f i)) ≤ dues i := by
    obtain ⟨u,hcap,hb⟩ := hhigh i
    specialize h i
    have hcut : stock k a w z q₀ J₀ L₀ d n ≤ frame k (A i) w z q₀ J₀ (U i) := by
      intro F hF
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := joint_box.mp (stock_le hF)
      exact joint_box.mpr ⟨h₁.trans (ha i),h₂,h₃,h₄,h₅,h₆.trans (hu i)⟩
    have hh' := modTest_boundC (H:=H) hh
      (h.size.trans (ha i)) h.width h.cap h.joint h.fourth (h.sloped.trans (hu i)) (hp i) hb (show θ i-μ i ≤ u by have := ht₀ i;omega)
      (stock k a w z q₀ J₀ L₀ d n) hcut
    have hl := hfee i
    simp only [zero_mul,zero_add,add_zero] at hl
    unfold f
    omega
  exact (sum_le_sum (s:=univ) (fun i _ => hf i)).trans bal

end Pine71.Bevel.Tilt.Four
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
variable [Fintype ι] [CharP k 2130706433]

variable {levels dues : ι → ℕ}
theorem varying_archive (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (flux : ∀ i, Flight ⟨0,0,0⟩ 0 H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (levels i) e (dues i) (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : ∑ i,dues i ≤ 262144*δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => payAt (levels i) e 0 (μ i)) H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ J₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h
  have h₃ := exact_rank (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank (J₀:=J₀-J₁) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := varying_reserve flux bal ht hh hf hc (131071+h) (n+h*a)
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hM := flux i₀
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.fourth hM.sloped ht hp pin msg (fun i => payAt (levels i) e 0 (μ i))
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Pine71.Bevel.Tilt.Four
end
noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

structure Varied {ι : Type} [Fintype ι] (levels dues : ι → ℕ) (b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c : ℕ) : Prop where
  meter : ∀ i,Flight ⟨0,0,0⟩ 0 b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (levels i) e (dues i) L h
  total : ∑ i, dues i ≤ 262144*δ
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀

variable {levels dues : ι → ℕ}
theorem interpolateVaried {ω : Coord → ℕ} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hjt : topTag H=J₁) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Varied levels dues H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
    (home : ∀ P ∈ shelf k l a w z q₀ J₀ L₀, Banner.project k φ P ∈ FourthMotion.roof φ l AB ω (w+1))
    (ht : ∑ t ∈ range (w+1),
      FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) ω
        (weightedTotalDegree ω (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt (levels i) e 0 (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ FourthMotion.roof φ l AB ω (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topTag H≤J₁ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
  have h₁ := varying_archive hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.total hM.whole hM.extra
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have meter := hM.meter i₀
  have hf₀ : FourthMotion.FrameBounds.allows AB (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
    exact ⟨meter.size,meter.width,meter.cap,meter.joint,meter.fourth⟩
  have hr (t : ℕ) := FourthMotion.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
    (FourthMotion.roof_start φ l AB ω) (FourthMotion.roof_mono φ l AB ω)
    (fun _ => FourthMotion.roof_finite) (fun t _ => hr t)
    (fun P hP => home P (palette_mono le_rfl stock_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h

  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel.Tilt.Four
end
end PartP16DualFlight

section PartP16DuoTicket
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Pine71.Bevel
open Contact Swell Biv Finset Spire.Third.Cliff Tilt.Four
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w y z L : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Finset ι}

structure DuoTicket where
  low : ℕ
  high : ℕ
  members : ℕ
  base : ℕ
  reduction : ℕ
  level : ℕ
  stride : ℕ
  full : ℕ
  reduced : ℕ
  charge : ℕ

namespace DuoTicket

def levels (x : DuoTicket) (Q : Finset ι) (i : ι) :=
  if i∈Q then x.base-x.reduction else x.base
def dues (x : DuoTicket) (Q : Finset ι) (i : ι) :=
  if i∈Q then x.reduced else x.full

def works (x : DuoTicket) (b u a w z p r l d c j : ℕ) :=
  let edge := Tilt.Four.cornerB b u a w z p (2*z) (a+w) 2 r 4 (b+u) l x.level x.stride x.charge c
  decide (d≤x.stride ∧ 132140*b≤j ∧ x.stride*(j+178305-131071)+j+131071*(a-b)≤x.level*178305 ∧
    a≤l ∧ a-b≤a+w-(b+u) ∧ x.reduced≤x.full ∧ 25*x.members≤39*x.low+24 ∧
    262144*x.full+x.members*x.reduced ≤ 262144*x.charge+x.members*x.full ∧
    x.level*178305+x.reduction*x.high ≤ x.base*178305) &&
  localOK a w z p (2*z) (a+w) && localOK (a-b) (w-u) (z-2) (p-r) (2*z-4) (a+w-(b+u)) &&
  edge (131071*b) 0 && edge (132140*b) 1069 && edge j 0 && edge j 1069 &&
  lifts b u a w z p (2*z) r u 0 x.base x.stride x.full 0 0 0 &&
  lifts b u a w z p (2*z) r u 0 (x.base-x.reduction) x.stride x.reduced 0 0 0

theorem paid (x : DuoTicket) (hn : Fintype.card ι=262144)
    (hc : x.members ≤ Q.card) (hu : x.reduced≤x.full)
    (ht : 262144*x.full+x.members*x.reduced ≤ 262144*x.charge+x.members*x.full) :
    ∑ i,x.dues Q i ≤ 262144*x.charge := by
  have he (i : ι) : x.dues Q i + (if i∈Q then x.full else 0) =
      x.full + (if i∈Q then x.reduced else 0) := by
    unfold dues
    split <;> omega
  have hv := Finset.sum_congr (s₁:=univ) rfl (fun i _ => he i)
  simp only [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,hn,smul_eq_mul] at hv
  have hm := Nat.mul_le_mul_right (x.full-x.reduced) hc
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at hm
  have h₁ := Nat.mul_le_mul_left x.members hu
  have h₂ := Nat.mul_le_mul_left Q.card hu
  omega

variable {x : DuoTicket}
theorem sound (hx : x.works b u a w z p r l d c j=true)
    (hn : Fintype.card ι=262144)
    (hlo : x.low≤n) (hhi : n≤x.high) (hc : 39*n<25*Q.card)
    (hh : h≤1069) (hr : L≤j) (hd : (131071+h)*b≤L) :
    d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    x.level*178305+x.reduction*n≤x.base*178305 ∧
    Varied (x.levels Q) (x.dues Q) b u L h l a w z p (2*z) (a+w) 2 r 4 (b+u)
      x.level x.stride x.charge c := by
  simp only [works,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨he,hj,hk,hl,hr₀,h₁,h₂,h₃,h₄⟩,hA⟩,hB⟩,h₀⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := hx
  have ha : allowed 131071 j x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  refine ⟨he,Tilt.heightDown ha hr hh,(Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _).trans h₄,
    ?_,x.paid hn (by omega) h₁ h₃,hl,by omega,hr₀,hw,?_⟩
  · intro i
    have ha := swings_lifts (J:=0) (σ:=0) (δ:=x.full) h₈ 0 L h
    have hb := swings_lifts (J:=0) (σ:=0) (δ:=x.reduced) h₉ 0 L h
    simp only [Nat.sub_zero,grantVault,mul_zero,add_zero] at ha hb
    unfold levels dues
    split
    · exact hb
    exact ha
  have hi : 131071*b≤L := (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd
  have hleft := Tilt.Four.corner_soundB hA hB h₀
  have hright := Tilt.Four.corner_soundB hA hB h₅
  have hlo' : max (131071*b) ((131071+0)*b)=131071*b := by omega
  have hhi' : max (131071*b) (132140*b)=132140*b := by omega
  rw [←hlo'] at hleft
  rw [←hhi'] at hright
  exact Tilt.Four.glide_from (N:=0) (σ:=0) (R:=0) (δ:=x.charge) (Nat.zero_le _) ha (.inl le_rfl)
    (by omega) hleft hright (Tilt.Four.corner_soundB hA hB h₆) (Tilt.Four.corner_soundB hA hB h₇) hh hi hr hd
end DuoTicket
end Pine71.Bevel
end PartP16DuoTicket

section PartP16DualContact
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Bevel

variable {Q : Finset I} {A B : Polynomial k} {x : DuoTicket}

open Polynomial in
theorem label_cap (τ : Trace ρ fam D S)
    (hA : A.natDegree ≤ 131071+D.natDegree+s) (hB : B.natDegree≤s)
    (hQ : ∀ i∈Q, B.eval (grid ρ i)≠0 ∧ A.eval (grid ρ i) = word ρ fam i*B.eval (grid ρ i))
    (hne : P*B≠A) (hp : P.natDegree≤131071+D.natDegree)
    (hJ : ∀ i∈J, P.eval (grid ρ i)=word ρ fam i) :
    (J∩Q).card ≤ 132140+s := by
  have hn := τ.short
  have hd : (P*B-A).natDegree ≤ 131071+D.natDegree+s :=
    (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hp hB)) hA)
  refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
    (grid_inj ρ).injOn ?_) (hd.trans (by omega))
  intro i hi
  obtain ⟨hl,hr⟩ := mem_inter.mp hi
  rw [Polynomial.eval_sub,Polynomial.eval_mul,hJ i hl,(hQ i hr).2,sub_self]

theorem DuoTicket_mass
    (hc : J.card=178305)
    (hb : m*178305+x.reduction*(132140+s)≤x.base*178305)
    (hd : (J∩Q).card ≤ 132140+s) :
    m*J.card ≤ ∑ i∈J,payAt (x.levels Q i) e 0 (μ i) + e*∑ i∈J,μ i := by
  have hv (i : I) : x.base ≤ payAt (x.levels Q i) e 0 (μ i) + e*μ i +
      (if i∈Q then x.reduction else 0) := by
    simp only [payAt,Sprig.supplement,DuoTicket.levels,tsub_zero,zero_mul,add_zero]
    split <;> omega
  have h := Finset.sum_le_sum (s:=J) (fun i _ => hv i)
  have he : J.filter (fun i => i∈Q)=J∩Q := by ext;simp
  rw [sum_const,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,he,sum_const,smul_eq_mul,smul_eq_mul,
    hc,mul_comm 178305 x.base,mul_comm _ x.reduction] at h
  rw [hc]
  exact Nat.le_of_add_le_add_right
    ((Nat.add_le_add_left (Nat.mul_le_mul_left x.reduction hd) (m*178305)).trans (hb.trans h))

theorem Trace.dualFurther (τ : Trace ρ fam D S)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 8)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hA : A.natDegree ≤ 131071+D.natDegree+s) (hB : B.natDegree≤s)
    (hQ : ∀ i∈Q, B.eval (grid ρ i)≠0 ∧ A.eval (grid ρ i) = word ρ fam i*B.eval (grid ρ i))
    (hne : (fam.g z).map ρ*B≠A)
    (hb : m*178305+x.reduction*(132140+s)≤x.base*178305)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => payAt (x.levels Q i) e 0 (μ i)) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (h₁ : 47234*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne₀ := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hx := DuoTicket_mass (μ:=μ) (e:=e) hc hb (label_cap τ hA hB hQ hne ctx.degree ctx.hits)
  have hp := τ.cost_eq ha hc a
  rw [←ctx.mass,mul_add] at hp
  refine ctx.triangle_paid (e:=e) (v:=0) hne₀ hzero hu hε τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl) ?_ h₁ h₂ hy
  rw [tsub_zero]
  suffices limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e + D.natDegree*a +
      e*δ + e*(∑ i∈J,μ i) ≤ (D.natDegree*a + ∑ i∈J,payAt (x.levels Q i) e 0 (μ i)) + e*(∑ i∈J,μ i) from
    Nat.le_of_add_le_add_right this
  have hs := hp.le.trans (Nat.add_le_add_right hx (D.natDegree*a))
  simpa only [add_assoc,add_comm,add_left_comm] using hs

end Pine71.Swell
end
end PartP16DualContact

section PartP16DualTrace
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Bevel.Tilt Bevel.Tilt.Four
open FourthMotion in
private theorem into_duo_dense {R₀ L₀ : ℕ} {P : Labels k} (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hP : P ∈ Four.shelf k l a w z₀ p R₀ L₀) :
    Banner.project k φ P∈FourthMotion.roof φ l ⟨a,w,z₀,p,R₀⟩ (DoubleCut.rate 2) (w+1) := by
  obtain ⟨hd,hf⟩ := Four.in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply FourthMotion.mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨hv,hR,_⟩ := mem_filter.mp (Four.member.mp (hf i) _ hx)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
  have hw := (Hinge.inside.mp hv).2.1
  change DoubleCut.mark 2 x<w+1
  rw [DoubleCut.mark_eq,if_pos rfl]
  rw [ord_eq] at hw
  omega


private theorem denseTag (he : Clipped.endWeight H=2) (hi : Raw.index H≤7) : topTag H=4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Contact.ord x ≤ Raw.index H := le_sup (f:=Finsupp.weight Fin.val) hx
    rw [tag4_eq]
    rw [Contact.ord_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega


namespace Affine
theorem distinctStage {U V : Polynomial k} (hV : V≠0) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (table : Concrete k fam jets)
    (ht : endWeight H=2)
    (hu : 6≤wt ∧ wt≤7) (hb : sz≤17)
    (hplus : extraIncome sz wt < (hits fam jets H).card)
    (hl : 8≤sz) (hu₆ : wt=6)
    (hφ : Banner.principal φ (toE H)) (hff : Fractions φ.toRingHom) :
    ∃ (σ : Scheme) (A : Finset K) (δ' : Derivation ℤ Φ Φ), Stage wt tp 1 σ ∧
      A⊆hits fam jets H ∧ budget σ sz wt<A.card ∧ (∀ z∈A,(fam.g z).map ρ*V ≠ U) ∧
      Highway σ φ δ' table.d (toE H) jets A sz wt := by
  have he : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans ((Clipped.base_top H).trans ht)
  have hn : pderiv 3 (pderiv 3 (toE H)) ≠ 0 := by
    rw [pderiv_map,pderiv_map]
    exact base_ne (second7_ne ht)
  have hf := hh.full
  have hp : DoubleCut.topPair (toE H)=tp := SlopeTrim.base_pair H
  rw [hu₆] at hf
  obtain ⟨fast,cut,δ',hpath⟩ := choice 10 (by decide) hp hf table hφ hff he hn hl hb (by intro _ h;omega)
  let σ : Scheme := ((10,tp,if fast=true ∧ tp=2 then cut else false),fast)
  obtain ⟨A,hA,hcard,hsecond⟩ := sample15 (σ:=σ) g hh hu.1 hu.2 ht hl hb rfl hplus
  let good (z : K) := (fam.g z).map ρ*V ≠ U
  have hc : (A.filter (fun z => ¬good z)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro z hz y hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have hm := mul_right_cancel₀ hV ((not_ne_iff.mp hz').trans (not_ne_iff.mp hy').symm)
    by_contra hne
    exact fam.distinct (mem_filter.mp (hA hz)).1 (mem_filter.mp (hA hy)).1 hne
      (Polynomial.map_injective ρ ρ.injective hm)
  have ht := Finset.card_filter_add_card_filter_not good (s:=A)
  refine ⟨σ,A.filter good,δ',?_,Subset.trans (filter_subset ..) hA,by omega,
    fun z hz => (mem_filter.mp hz).2,.inr ⟨hpath,.inl hu₆,fun z hz => hsecond z (mem_filter.mp hz).1⟩⟩
  rw [Stage,if_neg (by decide : ¬(1:ℕ)=0),if_pos hu₆]
  exact ⟨fast,cut,rfl⟩

end Affine

theorem Trace.dense {x : DuoTicket} {Q : Finset I} {U V : Polynomial k} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hw : endWeight H=2)
    (hu : 6≤wt ∧ wt≤7) (hb : sz≤17)
    (hplus : Affine.extraIncome sz wt < (hits fam jets H).card)
    (hbl : 8≤sz) (hu₆ : wt=6) (hwt : tp=2 → bw=6)
    (hV : V≠0) (hheight : U.natDegree ≤ 131071+D.natDegree+s) (hden : V.natDegree≤s)
    (hQ : ∀ i∈Q, V.eval (grid ρ i)≠0 ∧ U.eval (grid ρ i) = word ρ fam i*V.eval (grid ρ i))
    (hmass : 39*(132140+s)<25*Q.card)
    (firm : Affine.Firm 1 sz wt tp bw a w z₀ p l d c)
    (ok : x.works sz wt a w z₀ p tp l d c j = true)
    (hlo : x.low≤132140+s) (hhi : 132140+s≤x.high) (hj : alt≤j) :
    False := by
  obtain ⟨hs,ht⟩ := slope_range H
  have hd := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  obtain ⟨hstep,hallow,hfund,plan⟩ := DuoTicket.sound ok IRSProfile.card_index hlo hhi hmass τ.short hj hd
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by rw [IRSProfile.card_index];decide)
  have meter := plan.meter i₀
  obtain ⟨L,hL,hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  obtain ⟨σ,B,δ',hmode,hB,hcard,hnon,hpath⟩ := Affine.distinctStage (U:=U) hV g hh table hw hu hb hplus hbl hu₆ hφ hf
  have page := firm σ hmode
  have ht₄ := denseTag hw hu.2
  let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
  have hA : A.allows (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only [A]
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄]
    exact ⟨meter.size,meter.width,meter.cap,meter.joint,meter.fourth⟩
  have hdeg : weightedTotalDegree (Affine.scaleV tp) (toE H)=Affine.shiftV tp bw := by
    unfold Affine.scaleV Affine.shiftV
    by_cases h : tp=2
    · rw [if_pos h,if_pos h,SlopeTrim.span_two,SlopeTrim.base_pair,h]
    rw [if_neg h,if_neg h]
    rfl
  have ho : Affine.orderV sz wt tp bw a w z₀ p := by
    have hr := FourthMotion.row_order (ω:=Affine.scaleV tp) hφ (base_ne hh.prime.ne_zero) hA
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄,hdeg] at hr
    exact hr
  obtain ⟨r,hc,hval⟩ := page.supply ho
  have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) (Affine.scaleV tp)
      (weightedTotalDegree (Affine.scaleV tp) (toE H)) t*r t ≤ c := by
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄,hdeg]
    exact hc
  have hs' : topSlope H≤sz+wt := by omega
  have hs₁ : topSlope H = sz+wt ∨ a-sz+(w-wt)≤a+w-(sz+wt) :=
    .inr (by have := meter.size;have := meter.width;omega)
  have home : ∀ P∈Four.shelf k l a w z₀ p (2*z₀) (a+w),
      Banner.project k φ P∈FourthMotion.roof φ l A (Affine.scaleV tp) (w+1) := by
    intro P hP
    unfold Affine.scaleV
    split
    · exact into_duo_dense φ hP
    exact FourthMotion.into_roof φ hP
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateVaried hh.toAtom τ.positive
    hw rfl ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
    (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hφ plan home charge
  have hW : tp=2 → DoubleCut.spanIndex 2 (toE H)=4 ∧ bw=6 := by
    intro h
    refine ⟨?_,hwt h⟩
    rw [DoubleCut.spanIndex,SlopeTrim.span_two,SlopeTrim.base_pair,h]
  have sub := hh.full.restrict hB (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Affine.rejectDuo sub table hcard hh.band (hh.toAtom.short g.seed) hpath hφ hf
    ρ h₀ hroof hW page.toBasics (hval n hn) τ.short hstep
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.dualFurther hh (by omega) hμ hφ hallow hheight hden hQ (hnon z hz')
    hfund hy (mem_filter.mpr ⟨hB hz',hr⟩) h₁ h₂

end Pine71.Swell
end
end PartP16DualTrace
