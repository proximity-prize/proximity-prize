import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.BevelBend
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.Slateord8_16
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
-- SpotReserve
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
/-- For the sloped rows the lower bound also uses the top coefficient. -/
def quota(b _s M:ℕ):ℕ:=
 if b≤7 then
  let v:=M-(if M≤7 then 1 else 2)
  v*178295+(v-(b-2))*83849+2*131071
 else if M≤7 then (M-1)*178295+2*131071
 else if M=8∧b≤10 then 1441783
 else 0
def threshold(b u a w L₀ L₁:ℕ):ℕ:=
 if a-b+(w-u)≤L₀-L₁ then 0 else L₁
def Balance[Fintype ι](b s L:ℕ)(μ:ι→ℕ):=
 ∀M,quota b s M≤(∑i,(M-μ i))+L
structure Sliding(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
 localFee:∃M v r,262144*r≤v*(quota b (threshold b u a w L₀ L₁) M-L) ∧
  ∀j≤b+u,
  bill a w z q₀ L₀ (m-e*j)+v*(M-j)≤δ+r +
   bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-(e+1)*j)
variable[Fintype ι]{δ L:ℕ}
theorem reserve_sliding[CharP k 2130706433](h:Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L)(bal:Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) L μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 obtain⟨M,v,r,cap,fee⟩:=h.localFee
 obtain⟨u,hu,hb⟩:=h.high
 have hf (i:ι):finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
   v*(M-μ i)≤δ+r:=by
  have hh':=modTest_boundC (H:=H) hh
   h.size h.width h.cap h.joint h.sloped (hp i) hb (show m-e*μ i-μ i≤u by omega)
   (stock k a w z q₀ L₀ d n) stock_le
  have hl:=fee (μ i) (contact_bound hH (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 have bound:=cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (bal M)))
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end Aster71.Bevel.Spot
end
end
section
set_option Elab.async false
set_option linter.all false
-- SpotCarry
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
variable [Fintype ι] [CharP k 2130706433]
theorem archive_sliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H))
    (bal : Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) (altitude (131071+D.natDegree) H) μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end Aster71.Bevel.Spot
end
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}
variable {bdr : ℕ → ℕ}
structure Flexible (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : Sliding b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable [Fintype ι] [CharP k 2130706433]
theorem interpolateSliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : ∀ s≤topSlope H, Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have hs' : threshold H.totalDegree (Raw.index H) a w L₀ L₁ ≤ topSlope H := by
    unfold threshold
    split
    · exact Nat.zero_le _
    · omega
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter (bal _ hs') hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩
end Aster71.Bevel.Spot
end
end
section
set_option Elab.async false
set_option linter.all false
-- SpotMeter
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable{M B C J:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def slideTest(b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J:ℕ):=
 decide (262144*C≤B*(quota b (threshold b u a w L₀ L₁) M-J)) &&
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
 (if a+w≤L₀ then
   decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>decide (B*(M-j)≤δ+C) &&
    bulkTest b u a w z p t₀ r₀ (m-e*j) j (δ+C-B*(M-j))) (b+u+1)
  else
   let y:=a+w-L₀
   let v:=a-b+(w-u)-(L₀-L₁)
   decide (L₀-L₁≤a-b+(w-u)∧v≤y) &&
   checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
   Tests.check (fun j=>decide (B*(M-j)≤δ+C) &&
    rebateTest b u a w z p t₀ r₀ y v (m-e*j) j (δ+C-B*(M-j))) (b+u+1))
theorem slide_sound{L:ℕ}(h:slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J=true)
  (hl:L≤J):Sliding b u a w z p L₀ t₀ r₀ L₁ m e δ L:=by
 unfold slideTest at h
 rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
 obtain⟨⟨⟨he,ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨ha,hw,hz,hp,hL,hotTest_sound ht,M,B,C,he.trans
  (Nat.mul_le_mul_left B (Nat.sub_le_sub_left hl _)),fun j hj=> ?_⟩
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 split at h
 next h₀=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at h
  rw[bill_full h₀,bill_full h.1]
  have hv:=Tests.checked h.2 (Nat.lt_succ_of_le hj)
  rw[Bool.and_eq_true,decide_eq_true_eq] at hv
  have hh:=bulkTest_sound hv.2
  omega
 next h₀=>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩:=h
  have he:=Tests.checked h (Nat.lt_succ_of_le hj)
  rw[Bool.and_eq_true,decide_eq_true_eq] at he
  have hh:=rebate_sound (δ:=δ+C-B*(M-j)) (j:=j) hy ((fit_sound h₁).lower (Nat.sub_le m (e*j)))
   ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
   he.2
  rw[Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
  omega
end Aster71.Bevel.Spot
end
end
section
set_option Elab.async false
set_option linter.all false
-- SpotCoverage
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {K₀:Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form K₀} {x y:Shape} {α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open Banner
variable {k i' h' k':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem allowed_page (ha:allowed 131071 j m e) (hl:L≤j) (hh:h≤952):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem page_line (hh:h≤952) (hline:OnLine p q 0 h 952) (hi:i=131071*b∨132023*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132023*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤132023))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132023 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
def GoodB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h
theorem GoodB.linear (hp:0<p+q)
  (hj:OnLine p q i j k) (hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e) (hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem GoodB.trapezoid (hs:allowed 131071 j m e)
  (hi:i=131071*b∨132023*b≤ i) (hj:max i (132023*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132023*b)) 952)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 952)
  (hh:h≤952) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_page hs (hh₀.trans hr) hh
 have hy:=allowed_page hs le_rfl hh
 have hA:=GoodB.linear hp (page_line hh hq hi) hq
  (allowed_page hs (hl.trans hr) (by decide)) hx
  (allowed_page hs hj le_rfl) h₀ h₁
 have hB:=GoodB.linear hp (OnLine.fixed p q j) hq
  (allowed_page hs le_rfl (by decide)) hy
  (allowed_page hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr hh) hy hA hB
def cornerB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀ <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
theorem corner_soundB (ha:Model a w z q₀) (ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc
end Aster71.Bevel.Spot
end
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def ready (a w z p L:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-L) 0
theorem ready_sound (hh:ready a w z p L=true):
  Model a w z p∧Fit a w z p (a+w-L):=by
 rw[ready,Bool.and_eq_true] at hh
 exact⟨modelTest_sound hh.1,(fit_sound hh.2).toFit⟩
end Aster71.Bevel.Spot
end
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure Ticket where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
 slope:ℕ
 weight:ℕ
 refund:ℕ
def Ticket.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132023*b)) 952 &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 952 &&
  slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j
def FundsB (b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem Ticket.sound (x:Ticket) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤952) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,Y₀,M,V,C⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
  unfold limitAt
  omega
 exact⟨a+w-Y₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,Spot.allowed_page ha hr hh,
  slide_sound hm hr,hL,hL₀,hL₁,hw,
  Spot.GoodB.trapezoid ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
   (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
   (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd⟩
end Aster71.Bevel.Spot
end
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤952→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h
def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem agree {xs:List Ticket}
  (hx:pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def MapReady (b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178295+1) 0 u
end Aster71.Bevel.Spot
end
end
section
set_option Elab.async false
set_option linter.all false
-- TiltOffer
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {θ x y z x' y' z' R R':ℚ}
def budget (b u:ℕ):=Tests.income b u-if 9≤b∧b≤14∧u=6 then 170000000000000 else 0
def fuel (b u:ℕ):=budget b u/1000000-(Tests.fee b u b u+719999999)/720000000-18
def cutTest (c m n t x y z r:ℕ):=
 decide (952*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem cut_sound (hi:0< i) (hj:0<j) (hk:0<k) (hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/952):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:952*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
structure Offer (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:952*k<y
 cap:y≤952*l
 gain:Cut (fuel b u) (952*(both b u a w l+drift b u l)) (drift b u l)
  (952*both b u a w l*47224) y (y-952*k) y (y/952)
 bend:Cut (fuel b u) (952*(both b u a w l+drift b u l)) (drift b u l)
  (952*both b u a w l*hazard u) y (y-952*k) e (y/952)
theorem Offer.interpolate (h:0≤θ) (h':θ≤1) (he:0<e)
  (h₀:Offer b u a w l e x y) (h₁:Offer b u a w l e x' y'):
  Offer b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/952) (y'/952)=blend θ y y'/952:=by unfold blend;ring
 have hD:blend θ (y-952*x) (y'-952*x')=blend θ y y'-952*blend θ x x':=by unfold blend;ring
 constructor
 · exact(blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr
end Aster71.Swell.Tilt
end
end
/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {μ τ κ y:ℚ}
def nodeTest (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (952*k<y∧y≤952*l) &&
  cutTest (fuel b u) (952*(m+n)) n (952*m*47224) y (y-952*k) y y &&
  cutTest (fuel b u) (952*(m+n)) n (952*m*hazard u) y (y-952*k) e y
theorem node_sound (he:0<e) (h:nodeTest b u a w l e k j=true):
  Offer b u a w l e k j:=by
 simp only[nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def Slash (c m n k:ℕ) (μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash (hp:0<y) (he:0<e)
  (hc:Cut c (952*(m+n)) n (952*m*47224) y (y-952*k) y (y/952))
  (hd:Cut c (952*(m+n)) n (952*m*t) y (y-952*k) e (y/952)):
  Slash c m n k (952/max 47224 ((t:ℚ)*y/e)) (y/952):=by
 unfold Cut at hc hd
 have hpay:(((952*(m+n):ℕ):ℚ))/(y*(y/952))=((m:ℚ)+n)/((y/952)*(y/952)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/952-k=(y-952*k)/952:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-952*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-952*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem Offer.slope (he:0<e) (h:Offer b u a w l e k y):
  ∃κ μ τ:ℚ,47224≤κ∧0<μ∧k<τ∧τ≤l∧952=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47224 ((hazard u:ℚ)*y/e)
 have hk:47224≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,952/κ,y/952,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
end Aster71.Swell.Tilt
end
end
/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Tests
variable {μ τ:ℚ}
theorem Slash.toll (hp:core b u) (hl:l<18000000) (hμ:0<μ) (hk:k<τ)
  (hh:Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((fuel b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def Suitable (b u a w l e q t r:ℕ):= ∃(k:ℕ) (y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧Offer b u a w l e k y
end Aster71.Swell.Tilt
end
end
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
theorem Offer.segment (he:0<e) (hi:i<j) (hx:x≤y) (hk:k≤j)
  (h₀:Offer b u a w l e i x) (h₁:Offer b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   Offer b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _
end Aster71.Swell.Tilt
end
end TiltOffer
section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {θ x y z x' y' z' R R':ℚ}
-- Split the discrete collision charge into two convex terms.
def Turn (c m n t:ℕ) (x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*952*t/((38*y+78*952*x)*z)+(952/2:ℚ)*t/(y*z))<c
theorem Turn.interpolate (h:0≤θ) (h':θ≤1)
  (hx:0<x) (hx':0<x') (hy:0<y) (hy':0<y') (hz:0<z) (hz':0<z')
  (hR:0<R) (hR':0<R')
  (h₀:Turn c m n t x y z R) (h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (38*y+78*952*x) (38*y'+78*952*x') =
   38*blend θ y y'+78*952*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*952*x by positivity)
  (show 0<38*y'+78*952*x' by positivity) hz hz' (show(0:ℚ)≤20*952*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(952/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)
theorem turn_sound (hi:0< i) (he:0<e) (hj:952*i<j)
  (h:cutTest c (952*(m+n)) n (39*952*t*j) j (j-952*i) ((38*j+40*952*i)*e) j=true):
  Turn c m n t i (j-952*i) e (j/952):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*952*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(952:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((952:ℚ)*(m+n))/(j*(j/952))=((m:ℚ)+n)/((j/952)*(j/952)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-952*i)+78*952*i=38*j+40*952*i by ring]
 field_simp
<;>ring
structure OfferF (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:952*k<y
 cap:y≤952*l
 gain:Cut (fuel b u) (952*(both b u a w l+drift b u l)) (drift b u l)
  (39*952*both b u a w l*47224) y (y-952*k) (38*y+40*952*k) (y/952)
 bend:Turn (fuel b u) (both b u a w l) (drift b u l)
  (both b u a w l*hazard u) k (y-952*k) e (y/952)
theorem OfferF.interpolate (h:0≤θ) (h':θ≤1) (he:0<e)
  (h₀:OfferF b u a w l e x y) (h₁:OfferF b u a w l e x' y'):
  OfferF b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/952) (y'/952)=blend θ y y'/952:=by unfold blend;ring
 have hD:blend θ (y-952*x) (y'-952*x')=blend θ y y'-952*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (38*y+40*952*x) (38*y'+40*952*x')=
     38*blend θ y y'+40*952*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*952*x by positivity) (show 0<38*y'+40*952*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr
def nodeTestF (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (0<k∧952*k<y∧y≤952*l) &&
  cutTest (fuel b u) (952*(m+n)) n (39*952*m*47224) y (y-952*k) (38*y+40*952*k) y &&
  cutTest (fuel b u) (952*(m+n)) n (39*952*(m*hazard u)*y) y (y-952*k) ((38*y+40*952*k)*e) y
theorem node_soundF (he:0<e) (h:nodeTestF b u a w l e k j=true):
  OfferF b u a w l e k j:=by
 simp only[nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*952*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩
def SlashF (c m n k:ℕ) (μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c
theorem slashF (hk:(0:ℚ)<k) (hp:952*k<y) (he:0<e)
  (hc:Cut c (952*(m+n)) n (39*952*m*47224) y (y-952*k) (38*y+40*952*k) (y/952))
  (hd:Turn c m n (m*t) (k:ℚ) (y-952*k) e (y/952)):
  SlashF c m n k (952/max 47224 ((t:ℚ)*y/e)) (y/952):=by
 unfold Cut at hc
 have hpay:(((952*(m+n):ℕ):ℚ))/(y*(y/952))=((m:ℚ)+n)/((y/952)*(y/952)):=by
  push_cast
  ring
 rw[hpay] at hc
 unfold Turn at hd
 unfold SlashF
 have hh:0<y:=by linarith
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/952-k=(y-952*k)/952:=by ring
 have hsmall:(952:ℚ)/max 47224 ((t:ℚ)*y/e)≤1/46:=by
  have hm:(47224:ℚ)≤ max 47224 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 rw[show(38:ℚ)*(y-952*k)+78*952*k=38*y+40*952*k by ring] at hd
 rw[Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   push_cast
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   push_cast
   field_simp
  <;>ring
theorem OfferF.slope (he:0<e) (h:OfferF b u a w l e k y):
  ∃κ μ τ:ℚ,47224≤κ∧0<μ∧k<τ∧τ≤l∧952=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47224 ((hazard u:ℚ)*y/e)
 have hk:47224≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,952/κ,y/952,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
open Tests
variable {μ τ:ℚ}
theorem SlashF.toll (hp:core b u) (hl:l<18000000) (hμ:0<μ) (hk₀:0<k) (hk:k<τ)
  (hh:SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((fuel b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.shiftWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def SuitableF (b u a w l e q t r:ℕ):= ∃(k:ℕ) (y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧OfferF b u a w l e k y
end Aster71.Swell.Tilt
end
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
theorem OfferF.segment (he:0<e) (hi:i<j) (hx:x≤y) (hk:k≤j)
  (h₀:OfferF b u a w l e i x) (h₁:OfferF b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   OfferF b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _
end Aster71.Swell.Tilt
end
end TiltTurn
section TiltCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
def pairTest (b u a w l e i x j y:ℕ):=
 (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
 (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)
def chainMix (b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest b u a w l e i x j y &&
   chainMix b u a w l e j y xs
theorem march_mix (he:0<e) (hk:k≤u*w/(6*radius u))
  (h:chainMix b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer b u a w l e s z∨OfferF b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def Mixed (b u a w l e q t r:ℕ):=
 Suitable b u a w l e q t r∨SuitableF b u a w l e q t r
theorem bdr_mix (he:0<e) (hq:q≤u) (ht:t≤w)
  (h:chainMix b u a w l e i x xs=true):
  Mixed b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def pageMix (b u a w l e i x:ℕ) (xs:List Node):=
 decide (floorCash u≤fuel b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && chainMix b u a w l e i x xs
end Aster71.Swell.Tilt
end
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z:ℕ} {cuts:List ℕ} {xs:List Node}
structure Basics (b u a w l e:ℕ):Prop where
 floor:floorCash u≤fuel b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b
theorem page_basic (h:pageMix b u a w l e i x xs=true):
  Basics b u a w l e∧chainMix b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure CardD (b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 supply:OrderedD b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)
end Aster71.Swell.Tilt
end
end TiltCard
end
section
set_option Elab.async false
set_option linter.all false
-- TiltMoving
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Tilt
set_option backward.isDefEq.respectTransparency false
open Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{K₀:Type} [Field K₀]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form K₀}{x y:Shape}{α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open Banner
variable{k i' h' k':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem tilt_down(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤952):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem tilt_line(hh:h≤952)(hline:OnLine p q 0 h 952)(hi:i=131071*b∨132023*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132023*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤132023))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132023 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
variable{R δ₀ δ₁:ℕ}
theorem moving(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem changing(hs:allowed 131071 j m e)
  (hi:i=131071*b∨132023*b≤ i)(hj:max i (132023*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+952*R) c i 0)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132023*b)) 952)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+952*R) c j 0)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 952)
  (hh:h≤952)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(952-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hx₀:OnLine p q (δ+952*R) (δ+(952-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 952).sub hq (by decide) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hh₀:=(max_le hl hd)
 have hx:=tilt_down hs (hh₀.trans hr) hh
 have hy:=tilt_down hs le_rfl hh
 have hA:=moving hp (tilt_line hh hq hi) hq hx₀
  (tilt_down hs (hl.trans hr) (by decide)) hx
  (tilt_down hs hj le_rfl) h₀ h₁
 have hB:=moving hp (OnLine.fixed p q j) hq hx₀
  (tilt_down hs le_rfl (by decide)) hy
  (tilt_down hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moving hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (tilt_down hs hr hh) hy hA hB
end Aster71.Bevel.Tilt
end
end
section
set_option Elab.async false
set_option linter.all false
-- TiltCoverage
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TiltCoverage
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {χ:ℕ}
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
structure Ticket where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
 slope:ℕ
 weight:ℕ
 refund:ℕ
 bonus:ℕ
 rate:ℕ
 cost:ℕ
def Ticket.check (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d+5*x.rate≤e∧(x.rate=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20)))∧(i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+952*x.cost) c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132023*b)) 952 &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+952*x.cost) c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 952 &&
  slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j x.bonus x.rate χ x.cost
def FundsB (b u a w z q₀ t₀ r₀ l d c χ g L h:ℕ):=
 ∃L₀ L₁ m e δ ξ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d+5*ξ≤e∧(ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
  allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem Ticket.sound (x:Ticket) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i=true)
  (hh:h≤952) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  FundsB b u a w z q₀ t₀ r₀ l d c χ g L h:=by
 rcases x with ⟨m,e,j,δ,Y₀,M,V,C,B,R,Z₁⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
  unfold limitAt
  omega
 exact⟨a+w-Y₀,b+g₁,m,e,δ+(952-h)*Z₁,R,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,hopt,tilt_down ha hr hh,
  slide_sound hm hr hh,hL,hL₀,hL₁,hw,
  by exact(changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
   (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
   (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩
end Aster71.Bevel.Tilt
end
end
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {χ:ℕ}
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁:ℕ):=
 ∀h L g,h≤952→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c χ g L h
def pack (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j (x.top+1) xs
theorem agree {xs:List Ticket}
  (hx:pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c χ j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c χ i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def MapReady (b u a w z q₀ t₀ r₀ l d c χ:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178295+1) 0 u
def firstSlope (χ i:ℕ):=if (χ=14∨χ=16) then 3 else 0
end Aster71.Bevel.Tilt
end
end
end TiltCoverage
section TiltPlans
namespace Aster71.Bevel.Tilt
end Aster71.Bevel.Tilt
end TiltPlans
namespace Aster71.Swell
def Affine.Span (b u r χ i j:ℕ):= ∃a w z p l d c,
  (∀q cut:Bool,Affine.CardD ((χ,r,if q=true∧r=2 then cut else false),q) b u a w z p r l d c)∧Bevel.Tilt.Coverage b u a w z p 2 r l d c χ i j (Bevel.Tilt.firstSlope χ j) u
def Affine.Window (b u r χ i j:ℕ):=
 ∀L,i≤L→ L<j→ Affine.Span b u r χ L (L+1)
def Affine.Plan (b u r χ:ℕ):=
 Affine.Window b u r χ (131071*b) ((b+u)*178295+1)
theorem Affine.Span.window {b u r χ i j:ℕ} (h:Affine.Span b u r χ i j):
  Affine.Window b u r χ i j:=by
 obtain⟨a,w,z,p,l,d,c,hs,hf⟩:=h
 intro L hlo hhi
 refine⟨a,w,z,p,l,d,c,hs,?_⟩
 intro h M g hh hd hl hr hg hx
 apply hf h M g hh hd (by omega) (by omega) _ hx
 unfold Bevel.Tilt.firstSlope at hg ⊢
 split_ifs at *<;>omega
theorem Affine.Window.join {b u r χ i j k:ℕ}
  (h:Affine.Window b u r χ i j) (h':Affine.Window b u r χ j k):
  Affine.Window b u r χ i k:=by
 intro L hlo hhi
 rcases lt_or_ge L j with ht|ht
 · exact h L hlo ht
 exact h' L ht hhi
end Aster71.Swell
end
