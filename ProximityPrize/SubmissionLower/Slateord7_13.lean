import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.BevelCouple
import ProximityPrize.SubmissionLower.AffineCard
set_option Elab.async false
set_option linter.all false
section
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
  v*178305+(v-(b-2))*83839+2*131071
 else if M≤7 then (M-1)*178305+2*131071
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

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable{L₀ L₁ t₀:ℕ}

open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable[Fintype ι][CharP k 2130706433]

theorem archive_sliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H))
  (bal:Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) (altitude (131071+D.natDegree) H) μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i=>m-e*μ i)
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

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable{L₀ L₁ t₀:ℕ}

open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}

variable{bdr:ℕ→ℕ}


structure Flexible(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:Sliding b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable[Fintype ι][CharP k 2130706433]

theorem interpolateSliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:∀s≤topSlope H,Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈DoubleCut.roofC φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
 have hs':threshold H.totalDegree (Raw.index H) a w L₀ L₁≤topSlope H:=by
  unfold threshold
  split
  · exact Nat.zero_le _
  · omega
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter (bal _ hs') hM.whole hM.extra
 have hr (t:ℕ):=DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
  (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
  (fun _=>DoubleCut.roof_finiteC) (fun t _=>hr t)
  (fun P hP=>DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h=>(caps.mp (stock_le h)).1) (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩



end Aster71.Bevel.Spot
end
end
section
-- SpotMeter
set_option linter.all false
set_option Elab.async false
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
namespace Aster71.Bevel.Spot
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
end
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
theorem allowed_page(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤980):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem page_line(hh:h≤980)(hline:OnLine p q 0 h 980)(hi:i=131071*b∨132051*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132051*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤132051))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132051 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

def GoodB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h

theorem GoodB.linear(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i')(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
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

theorem GoodB.trapezoid(hs:allowed 131071 j m e)
  (hi:i=131071*b∨132051*b≤ i)(hj:max i (132051*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132051*b)) 980)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 980)
  (hh:h≤980)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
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

def cornerB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀ <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))


theorem corner_soundB(ha:Model a w z q₀)(ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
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
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable{g g₀ g₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def ready(a w z p L:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-L) 0

theorem ready_sound(hh:ready a w z p L=true):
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
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable{g g₀ g₁:ℕ}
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

def Ticket.check(b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ)(x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨132051*b≤ i)∧max i (132051*b)≤j ∧
  e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132051*b)) 980 &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 980 &&
  slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j


def FundsB(b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

theorem Ticket.sound (x:Ticket) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤980) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L) :
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,Y₀,M,V,C⟩
 simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain ⟨hM,hF⟩:=ready_sound hA
 obtain ⟨hN,hG⟩:=ready_sound hB
 obtain ⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  unfold limitAt
  omega
 exact ⟨a+w-Y₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h => congrArg (b+·) (by omega:g=g₁)),he,Spot.allowed_page ha hr hh,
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
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable{g₀ g₁ g₂ i':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def Coverage(b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤980→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h

def pack(b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem agree{xs:List Ticket}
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

theorem Coverage.join(h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk

theorem Coverage.stack(h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk

def MapReady(b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178305+1) 0 u

theorem choose_funds(hm:MapReady b u a w z q₀ t₀ r₀ l d c)
  (hh:h≤980)(hd:(131071+h)*b≤L)(hr:L≤(b+u)*178305)(H:Form k)
  (hb:H.totalDegree=b)(hu:Raw.index H=u):
  ∃L₀ L₁ m e δ,topSlope H≤L₁∧(topSlope H=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
   allowed (131071+h) L m e∧Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=slope_range H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[FundsB,Nat.add_sub_of_le hs] at hx

end Aster71.Bevel.Spot
end
