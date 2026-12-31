import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.BevelCouple
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Paired7101
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
namespace Aster71.Hinge.Four
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Contact
variable{a w p n m k P R v r j b t x z e δ:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem tail_shift(hv:m+P+R≤a+v)(hp:2≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-2) R+triangle (R+1)*(v*(j+2-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)

theorem wide_shift(hp:2≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-2) (m-j) +
   tower w p*(peak a w p m*(j+2-b)):=by
 rw[correction,correction,tower,show(w-4)/2-(p-2)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-4-2*(p-2+1+i)=w-2*(p+1+i) by omega,
  show p-2+1+i=p+1+i-2 by omega]
 exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem narrow_shift(hp:1≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-1) (m-j) +
   tower w p*(peak a w p m*(j+2-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=wide_shift (p:=p+1) (by omega) hw hb hj
 rw[show p+1-2=p-1 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  simp only[Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1]
 have h₂:tower w (p+1)≤tower w p:=by
  unfold tower
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _=> ?_
  rw[show p+1+(i+1)=p+1+1+i by omega]
 rw[h₁]
 refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
 exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))

def budgetTail(a w p m b r j:ℕ):=
 let v:=peak a w p m
 rows w p*(v*(j+2-b)) +
  (if r=1 then tri (w-2*(p+1)+1)*tri (v-1) else 0)

theorem both(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=1∨r=2):
  correction a w p m≤correction (a-b) (w-4) (p-r) (m-j)+budgetTail a w p m b r j:=by
 simp only[budgetTail,rows_eq (by omega:2*p≤w),tri_eq]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact narrow_shift (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (2:ℕ)=1),Nat.add_zero]
   exact wide_shift hp (by omega) hb hj

def penalty(a w k m b j:ℕ):=
 Trim.changeFee (w-3*(k+1)) (w-4-3*(k-1+1)) (Trim.arg w m a k)
  (Trim.arg (w-4) (m-j) (a-b) (k-1))

theorem error_shift(b j:ℕ)(hw:4≤w)(hk:1≤k)(a m:ℕ):
  Trim.errorFix (a-b) (w-4) (k-1) (m-j)≤Trim.errorFix a w k m+penalty a w k m b j:=by
 unfold Trim.errorFix penalty
 exact Trim.change_bound (by omega) (by omega)

def approved(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-4) (k-1) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧1≤k∧2≤p∧2*(p+1)≤w∧(r=1∨r=2) ∧
   value a w k p m+12*(penalty a w k m b j+budgetTail a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-4) (k-1) (p-r) (m-j))

theorem approved_le(h:approved a w k p b r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-4) (k-1) (p-r) (m-j):=by
 simp only[approved,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 have u:=both hp hw hb hj hr
 have v:=error_shift b j (by omega:4≤w) hk a m
 omega

end Aster71.Hinge.Four
noncomputable section
namespace Aster71.Bevel.Four
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
def bulkTest(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (t₀=1∧u=4∧3*z≤w∧3*(z-1)≤w-4) && Hinge.Four.approved a w z p b r₀ m δ j

theorem bulkTest_sound(hh:bulkTest b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 simp only[bulkTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨rfl,rfl,hz,hk⟩,hh⟩:=hh
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.Four.approved_le hh

def rebateTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)

theorem rebate_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTest_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega


variable{B:ℕ}

def trim(B:ℕ)(a w z p y r t j:ℕ):=
 min y (min (a-B-t) (min ((a+4*p-t-w)/3)
  (min ((a-B+4*(p-r)-(t-j)-(w-4))/3)
   (min (a+2*(z+p)-t-w) (a-B+2*(z-1+(p-r))-(t-j)-(w-4))))))

def clipped(B:ℕ)(a w z p y l r t j δ:ℕ):=
 let h:=trim B a w z p y r t j
 let v:=h+l-(B+4)
 decide ((B+4)≤h+l∧v≤h) &&
  checksFit a w z p h t && checksFit (a-B) (w-4) (z-1) (p-r) v (t-j) &&
  rebateTest B 4 a w z p 1 r h v t j δ

def bare(w t j:ℕ):=2*t<3*w∨2*(t-j)<3*(w-4)
instance (w t j:ℕ):Decidable (bare w t j):=by unfold bare;infer_instance

def testOne(B:ℕ)(a w z p y l r t j δ:ℕ):=
 if bare w t j then Flat.testOrder B 4 a w y l t j δ else clipped B a w z p y l r t j δ

def extra(_a _w _z _p _y _l _r _t _j:ℕ):=(0:ℕ)

def need(B:ℕ):=
 max (262144*158+2797489*(B-2)+241*(131071*(B-2)))
  (max (262144*318+2797489*min (B-3) 5+241*(131071*(B-3)))
   (262144*397+2797489*min (B-4) 4+241*(131071*(B-4))))

def coupon(B:ℕ)(rare:Bool)(j:ℕ):ℕ:=
 if rare then 160*(B+4-j) else B-2-j

def base(B:ℕ)(rare:Bool):ℕ:=
 if rare then 160*(B+4)*262144-need B else if B=10 then 262142 else 262144

def rate(B:ℕ)(rare:Bool):ℕ:=
 if rare then 241 else if B=10 then 2 else 1

def credit(B:ℕ)(rare:Bool)(_l _r i:ℕ):ℕ:=
 base B rare-rate B rare*(i-131071*B)

def tariff(B:ℕ)(rare:Bool)(f i δ:ℕ):ℕ:=
 δ+rate B rare*f*(i-131071*B)

variable{rare:Bool}

def checkAt(B:ℕ)(rare:Bool)(a w z p y l r m e U f j:ℕ):=
 decide (B≤a∧4≤w∧1≤z∧r≤p∧l≤a+w-y∧coupon B rare 0*f≤U) &&
 Flat.hotTest (a-B) (w-4) m && hotTest (a-B) (w-4) (z-1) (p-r) m &&
 testOne B a w z p y l r (m-e*j) j (U-coupon B rare j*f)

def meter(B:ℕ)(rare:Bool)(a w z p y l r m e U f:ℕ):=
 Flat.check (fun j=>
  let x:=extra a w z p y l r (m-e*j) j
  checkAt B rare (a+x) w z p (y+x) l r m e U f j) (B+5)

def height(B:ℕ)(a w z p y r t j:ℕ):=
 if bare w t j then Flat.localCap B 4 a w y t else a+w-trim B a w z p y r t j

def column(w z t j:ℕ):=if bare w t j then w-4 else z

def localRank[CharP k 2130706433](B:ℕ)(H:Form k)(α β:k)(a w z p y d N t g h l:ℕ):=
 finrank k ((stock k a w z p (a+w-y) d N).map (modTestC H α β (a-B) (w-4) g h l t))

theorem local_fee_at[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:checkAt B rare a w z p Y₀ l r m e n f j=true)
  (hp:Precision α β H j)(hj:j≤(B+4))(d N:ℕ):
  localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)+coupon B rare j*f≤n:=by
 simp only[checkAt,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hb,hw,hz,hr,hl,hn⟩,ht⟩,hc⟩,he⟩:=h
 have hpay:=Nat.mul_le_mul_right f (show coupon B rare j≤coupon B rare 0 by unfold coupon;split_ifs<;>omega)
 suffices hh:localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)≤n-coupon B rare j*f by omega
 unfold testOne at he
 unfold column height
 by_cases h0:bare w (m-e*j) j
 · simp only[if_pos h0] at he ⊢
   unfold localRank
   obtain⟨t,ht,hB⟩:=Flat.hotTest_sound ht
   simp only[Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
   obtain⟨⟨hy,hi,hv⟩,hs⟩:=he
   have hc':a+w-Y₀≤Flat.localCap B 4 a w Y₀ (m-e*j):=
    Nat.sub_le_sub_left (min_le_left ..) _
   have hb':H∈frame k B 4 4 4 l:=
    joint_box.mpr ⟨(joint_box.mp hH).1,hu.le,(index_caps H).1.trans hu.le,
     (index_caps H).2.trans hu.le,(joint_box.mp hH).2.2.2.2⟩
   have hl':stock k a w z p (a+w-Y₀) d N ≤
     frame k a w w w (Flat.localCap B 4 a w Y₀ (m-e*j)):=by
    intro P hP
    obtain⟨h₁,h₂,_,_,h₅⟩:=joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h₁,h₂,(index_caps P).1.trans h₂,(index_caps P).2.trans h₂,h₅.trans hc'⟩
   have hx:=modTest_boundC hb' hb hw hw hw (hl.trans hc') hp hB
    (show m-e*j-j≤t by omega) _ hl'
   apply Nat.le_of_add_le_add_right
   refine hx.trans ?_
   unfold Flat.localCap
   rw[show a+w-Flat.localTrim B 4 a w Y₀ (m-e*j)-l =
     a-B+(w-4)-(Flat.localTrim B 4 a w Y₀ (m-e*j)+l-(B+4)) by omega]
   exact Flat.step_sound (Flat.plain_of hi) (Flat.plain_of hv) hs
 simp only[if_neg h0] at he ⊢
 unfold localRank
 obtain⟨t,hm,hB⟩:=hotTest_sound hc
 simp only[clipped,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩:=he
 have hc':a+w-Y₀≤a+w-trim B a w z p Y₀ r (m-e*j) j:=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':stock k a w z p (a+w-Y₀) d N ≤
   frame k a w z p (a+w-trim B a w z p Y₀ r (m-e*j) j):=by
  intro P hP
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hP)
  exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
 have hx:=modTest_boundC hH hb hw hz hr (hl.trans hc') hp hB
  (show m-e*j-j≤t by omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 rw[show a+w-trim B a w z p Y₀ r (m-e*j) j-l =
  a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by omega]
 exact rebate_sound hs (fit_sound hi) (fit_sound hv) he

theorem local_fee[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:meter B rare a w z p Y₀ l r m e n f=true)
  (hp:Precision α β H j)(hj:j≤(B+4))(d N:ℕ):
  let x:=extra a w z p Y₀ l r (m-e*j) j
  finrank k ((stock k a w z p (a+w-Y₀) d N).map
   (modTestC H α β (a+x-B) (w-4) (column w (z-1) (m-e*j) j)
    (column w (p-r) (m-e*j) j) (height B (a+x) w z p (Y₀+x) r (m-e*j) j-l) (m-e*j))) +
    coupon B rare j*f≤n:=by
 let x:=extra a w z p Y₀ l r (m-e*j) j
 have hc:checkAt B rare (a+x) w z p (Y₀+x) l r m e n f j=true:=
  by unfold meter at h;have h₀:=Flat.checked h (by omega:j<(B+5));exact h₀
 have he:=local_fee_at hH hu hc hp hj d N
 have hi:stock k a w z p (a+w-Y₀) d N≤ stock k (a+x) w z p (a+x+w-(Y₀+x)) d N:=by
  intro F hF
  refine stock_mem.mpr fun u hu=> ?_
  obtain⟨ht,hh⟩:=stock_mem.mp hF u hu
  obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=tile.mp ht
  exact⟨tile.mpr ⟨h₀.trans (Nat.le_add_right ..),h₁,h₂,h₃,by omega⟩,hh⟩
 unfold localRank at he
 exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hi)) _) he

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ} [CharP k 2130706433]

theorem level_credit(hc:Fintype.card ι=262144)
  (hs:160*(∑i,μ i)≤need B+241*(j-131071*B))(l r:ℕ):
  credit B true l r j≤ ∑i,coupon B true (μ i):=by
 have h (i:ι):160*(B+4)≤160*μ i+coupon B true (μ i):=by
  change 160*(B+4)≤160*μ i+160*(B+4-μ i)
  omega
 have hh:=sum_le_sum (s:=univ) fun i _=>h i
 simp only[sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
 change 160*(B+4)*262144-need B-241*(j-131071*B)≤_
 omega

theorem nine_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (hd:x.degree=9)(hw:x 0<7)(l r:ℕ):
  credit 9 false l r (altitude 131071 H)≤ ∑i,coupon 9 false (μ i):=by
 change 262144-1*(altitude 131071 H-1179639)≤ ∑i,(7-μ i)
 have:=crest_bound hi hc hp hx ht hw 131071
 omega

theorem nine_peak(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=9)(hu:Raw.index H=4)(hs:13≤topSlope H)(l r:ℕ):
  credit 9 false l r (altitude 131071 H)≤ ∑i,coupon 9 false (μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=hs.trans_eq ht.symm
 have hd:=deg_eq x
 rw[slope_eq] at hz
 rw[ord_eq] at hw
 exact nine_credit hi hc hp hx ht (by omega) (by omega) l r

theorem crest_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (hd:x.degree=9∧x 0≤6∨x.degree=10∧x 0≤7)
  (l r:ℕ):
  credit 10 false l r (altitude 131071 H)≤ ∑i,coupon 10 false (μ i):=by
 change 262142-2*(altitude 131071 H-1310710)≤ ∑i,(8-μ i)
 rcases hd with ⟨hd,hw⟩|⟨hd,hw⟩
 · let v:=fun i=>if x 0<μ i then 1 else (0:ℕ)
   have hv (i:ι):2≤(8-μ i)+2*v i:=by unfold v;split<;>omega
   have hh:=sum_le_sum (s:=univ) fun i _=>hv i
   simp only[sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
   have hr:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
    unfold v
    split
    · rw[pow_one];exact peak_zero (hp i).divides hx ht ‹_›
    rw[pow_zero];exact one_dvd _)
   have hz:=Raw.ceiling 131071 H x hx
   omega
 have:=crest_bound hi hc hp hx ht (by omega:x 0<8) 131071
 omega

theorem slope_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=10)(hu:Raw.index H=4)(hs:13≤topSlope H)(l r:ℕ):
  credit 10 false l r (altitude 131071 H)≤ ∑i,coupon 10 false (μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 refine crest_credit hi hc hp hx ht ?_ l r
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=hs.trans_eq ht.symm
 rw[slope_eq,deg_eq] at hz
 rw[deg_eq] at ha ⊢
 rw[ord_eq] at hw
 omega

theorem cap_four(hu:Raw.index H=4):Clipped.endWeight H≤1:=by
 refine Finset.sup_le fun x hx=> ?_
 have hh:Contact.ord x≤4:=(show Contact.ord x≤Raw.index H from
  Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
 rw[Clipped.tag_eq]
 rw[ord_eq] at hh
 omega
theorem topPair_cases(hu:Raw.index H=4)(htop:Clipped.endWeight H=1):
  DoubleCut.topPair H=1∨DoubleCut.topPair H=2:=by
 have hlo:1≤DoubleCut.topPair H:=by
  rw[←htop]
  refine Finset.sup_le fun x hx=> ?_
  have hj:Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
   Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
  rw[Clipped.tag_eq]
  rw[DoubleCut.tag_eq] at hj
  omega
 have hhi:DoubleCut.topPair H≤2:=by
  refine Finset.sup_le fun x hx=> ?_
  have hh:Contact.ord x≤4:=(show Contact.ord x≤Raw.index H from
   Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw[DoubleCut.tag_eq]
  rw[ord_eq] at hh
  omega
 omega



def advantage(B:ℕ)(a w z p y l r N i δ:ℕ):=
 δ+volume (a-B) (w-4) (z-1) (p-r) (a+w-y-l) 131071 (N-i) <
  volume a w z p (a+w-y) 131071 N

def ticket(B:ℕ)(rare:Bool)(a w z p y l r m e U f i δ:ℕ):=
 meter B rare a w z p y l r m e U f && decide (
  262144*U≤δ+base B rare*f)

theorem separate(hh:Raw.Atom R H)(hi:Function.Injective pin)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hb:H.totalDegree=B)(hu:Raw.index H=4)(ht:Clipped.endWeight H=1)
  (hr:DoubleCut.topPair H=r)(hs:topSlope H=l)
  (hP:credit B rare l r (altitude 131071 H)≤ ∑i,coupon B rare (μ i))
  (hm:ticket B rare a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
  (hg:advantage B a w z p Y₀ l r q (altitude 131071 H) (tariff B rare f (altitude 131071 H) δ)):
  ∃F∈physical k a w w 131071 q,¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k B 4 1 r l:=
  joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
 rw[ticket,Bool.and_eq_true,decide_eq_true_eq] at hm
 have h₀:volume a w z p (a+w-Y₀) 131071 q≤tariff B rare f (altitude 131071 H) δ +
   finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q):=by
  let col₁ i:=column w (z-1) (m-e*μ i) (μ i)
  let col₂ i:=column w (p-r) (m-e*μ i) (μ i)
  let dx i:=extra a w z p Y₀ l r (m-e*μ i) (μ i)
  let col₃ i:=height B (a+dx i) w z p (Y₀+dx i) r (m-e*μ i) (μ i)-l
  let g (i:ι):=modTestC H (pin i) (msg i) (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
   (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  let S:=stock k a w z p (a+w-Y₀) 131071 q
  have ha:=simultaneous (V:=stock k a w z p (a+w-Y₀) 131071 q)
   (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
    intro F hF ha
    refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=modTest_zeroC.mp (ha i)
    exact⟨G,hg⟩)
  rw[stock_dim] at ha
  refine ha.trans (Nat.add_le_add_right ?_ _)
  have hlocal:(∑i,finrank k (S.map (g i)))+(∑i,coupon B rare (μ i))*f≤262144*n:=by
   rw[sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
   refine sum_le_sum fun i _=>local_fee hf hu hm.1 (hp i) ?_ 131071 q
   have:=contact_bound hh (hp i).divides
   omega
  have hsum:=Nat.mul_le_mul_right f hP
  have hnum:=hm.2
  change (∑i,finrank k (S.map (g i)))≤tariff B rare f (altitude 131071 H) δ
  have hbase:base B rare≤credit B rare l r (altitude 131071 H) +
    rate B rare*(altitude 131071 H-131071*B):=by unfold credit;omega
  have hfee:=Nat.mul_le_mul_right f hbase
  rw[Nat.add_mul,show rate B rare*(altitude 131071 H-131071*B)*f =
   rate B rare*f*(altitude 131071 H-131071*B) by ring] at hfee
  unfold tariff
  omega
 by_contra! h
 have he:reserveC pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
   multipleC H a w z p (a+w-Y₀) 1 r l 131071 q:=by
  intro F hF
  obtain⟨hS,hc⟩:=in_reserveC.mp hF
  apply factor_physicalC (.inl ht) (.inl hr) (.inl hs) hS
  by_contra hn
  exact h F (stock_full hS) hn hc
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
 rw[hb,hu] at h₁
 exact(show ¬ volume a w z p (a+w-Y₀) 131071 q≤_ from Nat.not_le.mpr hg)
  (h₀.trans (Nat.add_le_add_left h₁ _))


def shapeTest(a w z p l:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-l) 0

theorem columns(ha:131071*a≤n)(hb:shapeTest a w z p l=true):
  volume a w z p l 131071 n+131071*valueDegree a w z p l =
  n*valueCount a w z p l:=by
 rw[shapeTest,Bool.and_eq_true] at hb
 have hf:=(fit_sound hb.2).toFit
 have hm:=modelTest_sound hb.1
 rw[valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
 have he:=sum_congr (s₁:=tiles a w z p l) (s₂:=tiles a w z p l) rfl
  (f:=fun x:Shape=>n-131071*x.degree+131071*x.degree) (g:=fun _=>n)
  (fun x hx=>Nat.sub_add_cancel ((Nat.mul_le_mul_left 131071 (tile.mp hx).1).trans ha))
 rw[he,sum_const,smul_eq_mul,mul_comm]

def volumeTest(B:ℕ)(a w z p y l r N i δ:ℕ):=
 let L:=a+w-y
 shapeTest a w z p L && shapeTest (a-B) (w-4) (z-1) (p-r) (L-l) &&
 decide (131071*a≤N∧131071*(a-B)≤N-i ∧
  δ+(N-i)*valueCount (a-B) (w-4) (z-1) (p-r) (L-l)+131071*valueDegree a w z p L <
  N*valueCount a w z p L+131071*valueDegree (a-B) (w-4) (z-1) (p-r) (L-l))

theorem volume_sound(h:volumeTest B a w z p Y₀ l r n i δ=true):
  advantage B a w z p Y₀ l r n i δ:=by
 simp only[volumeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hg⟩,ha,hb,h⟩:=h
 have h₁:=columns ha hf
 have h₂:=columns hb hg
 unfold advantage
 omega
end Aster71.Bevel.Four
end
noncomputable section
namespace Scalar7109.Discs
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Polynomial
open scoped Classical
section
variable{k:Type} [Field k]{n b e z m:ℕ}
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
abbrev Biv(k:Type) [Field k]:=Polynomial (Polynomial k)
variable{P:Biv k}{t:Polynomial k}

def res(P:Biv k)(b:ℕ):=resultant P (derivative P) b (b-1)
theorem move(hP:P.natDegree=b)(t:Polynomial k):
  res (taylor t P) b=res P b:=by
 let ι:=algebraMap (Polynomial k) (FractionRing (Polynomial k))
 have hi:Function.Injective ι:=IsFractionRing.injective _ _
 apply hi
 unfold res
 rw[←resultant_map_map,←resultant_map_map,←derivative_map,←derivative_map,map_taylor,←taylor_derivative]
 have hdeg:(P.map ι).natDegree=b:=(natDegree_map_eq_of_injective hi _).trans hP
 have he:=Aster71.Pool.resultant_shift (P.map ι)
  (show(derivative (P.map ι)).natDegree≤b-1 by
   simpa only[hdeg] using natDegree_derivative_le (P.map ι)) (ι t)
 rwa[hdeg] at he

theorem det_dvd{A:Matrix (Fin n) (Fin n) (Polynomial k)}(r c:Fin n→ℕ)
  (hw:∀i j,t^(r i-c j)∣A i j)
  (hh:e+∑j,c j≤ ∑i,r i):t^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 have h:e≤ ∑j,(r (σ j)-c j):=by
  have hsum:(∑j,r (σ j))≤(∑j,(r (σ j)-c j)) + ∑j,c j:=by
   rw[←sum_add_distrib]
   exact sum_le_sum fun _ _=>by omega
  rw[Equiv.sum_comp σ r] at hsum
  omega
 refine(pow_dvd_pow _ h).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun _ _=>hw _ _)

theorem det_high{A:Matrix (Fin n) (Fin n) (Polynomial k)}(r c:Fin n→ℕ)
  (hw:∀i j,A i j≠0→(A i j).natDegree+r i≤c j)
  (hh: ∑j,c j≤e+∑i,r i):A.det.natDegree≤e:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 by_cases hz: ∏j,A (σ j) j=0
 · simp[hz]
 refine(natDegree_mul_le ..).trans ?_
 rw[natDegree_intCast,zero_add]
 apply(natDegree_prod_le _ _).trans
 have hs:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun h=>hz (prod_eq_zero hj h)))
 rw[sum_add_distrib,Equiv.sum_comp σ r] at hs
 omega

def top(P:Biv k)(z:ℕ):=
 ∀i,P.coeff i≠0→(P.coeff i).natDegree+131071*i≤z

def fee(b z:ℕ):=(b+(b-1))*z-131071*(b*b)

theorem res_high (hp:top P z) (hb:0<b) (hu:b≤8) (hz:131071*b≤z) :
  (res P b).natDegree≤fee b z:=by
 let r (i:Fin (b+(b-1))):=131071*i.val
 let c (j:Fin (b+(b-1))):ℕ:=j.addCases
  (fun x:Fin b => z-131071+131071*x.val) (fun x:Fin (b-1) => z+131071*x.val)
 apply det_high r c
 · intro i j
   unfold sylvester r c
   rw [Matrix.of_apply]
   induction j using Fin.addCases with
   | left j =>
    rw [Fin.addCases_left,Fin.addCases_left]
    split
    next hj =>
     rw [coeff_derivative]
     intro hn
     have he:=hp _ (left_ne_zero_of_mul hn)
     refine (Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
     rw [←Nat.cast_succ,natDegree_natCast,add_zero]
     have:=hj.1
     omega
    exact fun hn => (hn rfl).elim
   | right j =>
    rw [Fin.addCases_right,Fin.addCases_right]
    split
    next hj =>
     intro hn
     have he:=hp _ hn
     have:=hj.1
     omega
    exact fun hn => (hn rfl).elim
 unfold c r
 rw [Fin.sum_univ_add,Fin.sum_univ_add]
 simp only [Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
  Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
 unfold fee
 interval_cases b <;> simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> omega

def lower(t:Polynomial k)(P:Biv k)(b:ℕ)(w:List ℕ):=
 ∀i:ℕ,i≤b→t^(w.getD i 0)∣P.coeff i

def charge(b:ℕ)(c:List ℕ)(j:Fin (b+(b-1))):ℕ:=
 j.addCases (fun u:Fin b=>c.getD u.val 0)
  (fun u:Fin (b-1)=>c.getD (b+u.val) 0)

def valid(b e:ℕ)(w r c:List ℕ):=
 (e+∑j,charge b c j≤ ∑i:Fin (b+(b-1)),r.getD i.val 0) ∧
 (∀(i:Fin (b+(b-1)))(j:Fin b),j.val≤ i.val→i.val≤j.val+(b-1) →
  r.getD i.val 0≤c.getD j.val 0+w.getD (i.val-j.val+1) 0) ∧
 (∀(i:Fin (b+(b-1)))(j:Fin (b-1)),j.val≤ i.val→i.val≤j.val+b →
  r.getD i.val 0≤c.getD (b+j.val) 0+w.getD (i.val-j.val) 0)

instance (b e:ℕ) (w r c:List ℕ):Decidable (valid b e w r c):=by
 unfold valid
 infer_instance

theorem res_low{w r c:List ℕ}(hl:lower t P b w)(h:valid b e w r c):
  t^e∣res P b:=by
 apply det_dvd (fun i=>r.getD i.val 0) (charge b c) _ h.1
 intro i j
 unfold sylvester charge
 rw[Matrix.of_apply]
 induction j using Fin.addCases with
 | left j=>
  rw[Fin.addCases_left,Fin.addCases_left]
  split
  next hj=>
   rw[coeff_derivative]
   have hh:=h.2.1 i j hj.1 hj.2
   have:=j.isLt
   have:=hj.2
   exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans
    (hl _ (by omega))) _
  exact dvd_zero _
 | right j=>
  rw[Fin.addCases_right,Fin.addCases_right]
  split
  next hj=>
   have hh:=h.2.2 i j hj.1 hj.2
   have:=hj.2
   exact(pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans (hl _ (by omega))
  exact dvd_zero _

end
section
variable{P Q G E:Biv k}{t:Polynomial k}
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
structure Gauge(k:Type) [Field k] where
 val:Polynomial k→ℤ
 mul:∀x y,x≠0→y≠0→val (x*y)=val x+val y
 sub:∀x y (b:ℤ),(x≠0→ b≤val x)→(y≠0→ b≤val y)→x-y≠0→ b≤val (x-y)

variable(g:Gauge k)(u:ℤ)
def low(P:Biv k)(b:ℤ):=
 ∀i,P.coeff i≠0→ b≤g.val (P.coeff i)+u*i

theorem first(h:P≠0):∃i,P.coeff i≠0 ∧
  ∀j,P.coeff j≠0→ g.val (P.coeff i)+u*i≤g.val (P.coeff j)+u*j ∧
   (g.val (P.coeff i)+u*i=g.val (P.coeff j)+u*j→i≤j):=by
 let f (i:ℕ):=g.val (P.coeff i)+u*i
 obtain⟨i,hi,he⟩:=exists_min_image P.support f (Polynomial.support_nonempty.mpr h)
 let A:=P.support.filter fun j=>f j=f i
 obtain⟨j,hj,hm⟩:=exists_min_image A id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
 obtain⟨hj,eq⟩:=mem_filter.mp hj
 refine⟨j,mem_support_iff.mp hj,fun r hr=>⟨eq.trans_le (he _ (mem_support_iff.mpr hr)),?_⟩⟩
 intro hx
 exact hm _ (mem_filter.mpr ⟨mem_support_iff.mpr hr,hx.symm.trans eq⟩)

theorem split_low{b:ℤ}(h:low g u (P*Q) b)
  (i j:ℕ)(hi:P.coeff i≠0)(hj:Q.coeff j≠0):
  b≤g.val (P.coeff i)+u*i+(g.val (Q.coeff j)+u*j):=by
 obtain⟨a,ha,hm⟩:=first g u (show P≠0 by intro he;rw[he,coeff_zero] at hi;contradiction)
 obtain⟨c,hc,hn⟩:=first g u (show Q≠0 by intro he;rw[he,coeff_zero] at hj;contradiction)
 apply le_trans _ (add_le_add (hm _ hi).1 (hn _ hj).1)
 by_contra! hsmall
 let f (p:ℕ×ℕ):=P.coeff p.1*Q.coeff p.2
 let M:=g.val (P.coeff a*Q.coeff c)+1
 have hm':M=g.val (P.coeff a)+g.val (Q.coeff c)+1:=by unfold M;rw[g.mul _ _ ha hc]
 have key (s:Finset (ℕ×ℕ)) (hs:∀p∈s,p.1+p.2=a+c∧p≠(a,c)):
   ∀x:Polynomial k,(x≠0→M≤g.val x) →
   x-∑p∈s,f p≠0→M≤g.val (x-∑p∈s,f p):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert p s hp ih=>
   intro x hx
   rw[sum_insert hp,←sub_sub]
   apply ih (fun r hr=>hs r (mem_insert_of_mem hr))
   apply g.sub _ _ _ hx
   intro hne
   obtain⟨he,hd⟩:=hs p (mem_insert_self ..)
   have h₁:=left_ne_zero_of_mul hne
   have h₂:=right_ne_zero_of_mul hne
   obtain⟨h₃,h₄⟩:=hm p.1 h₁
   obtain⟨h₅,h₆⟩:=hn p.2 h₂
   have he':u*(p.1:ℤ)+u*p.2=u*(a:ℤ)+u*c:=by
    rw[←mul_add,←mul_add,←Nat.cast_add,←Nat.cast_add,he]
   unfold f
   rw[g.mul _ _ h₁ h₂]
   by_contra! hh
   apply hd
   apply Prod.ext<;>simp only<;>omega
 have hh:(P*Q).coeff (a+c)≠0→M≤g.val ((P*Q).coeff (a+c)):=by
  intro hh
  have he:=h _ hh
  rw[Nat.cast_add,mul_add] at he
  omega
 have hmem:(a,c)∈antidiagonal (a+c):=by simp
 have he:=key ((antidiagonal (a+c)).erase (a,c)) (fun p hp=>
  ⟨mem_antidiagonal.mp (mem_erase.mp hp).2,(mem_erase.mp hp).1⟩) _ hh
 rw[coeff_mul,←add_sum_erase _ _ hmem,add_sub_cancel_right] at he
 have hh':g.val (P.coeff a*Q.coeff c)+1≤g.val (P.coeff a*Q.coeff c):=he (mul_ne_zero ha hc)
 omega

def highGauge(k:Type)[Field k]:Gauge k where
 val x:= -(x.natDegree:ℤ)
 mul x y hx hy:=by rw[natDegree_mul hx hy];omega
 sub x y b hx hy h:=by
  by_cases hx':x=0
  · subst x
    rw[zero_sub,natDegree_neg]
    exact hy (by simpa using h)
  by_cases hy':y=0
  · subst y
    rw[sub_zero]
    exact hx hx'
  have:=natDegree_sub_le x y
  specialize hx hx'
  specialize hy hy'
  omega

def localGauge(α:k)(v:ℕ):Gauge k where
 val x:= ↑(v*rootMultiplicity α x)
 mul x y hx hy:=by rw[rootMultiplicity_mul (mul_ne_zero hx hy),Nat.mul_add,Nat.cast_add]
 sub x y b hx hy h:=by
  by_cases hx':x=0
  · subst x
    have hy0:y≠0:=by simpa using h
    have hh:=(le_rootMultiplicity_iff h).mpr (dvd_sub (dvd_zero _) (pow_rootMultiplicity_dvd y α))
    exact(hy hy0).trans (by exact_mod_cast Nat.mul_le_mul_left v hh)
  by_cases hy':y=0
  · subst y
    rw[sub_zero]
    exact hx hx'
  have hl:min (rootMultiplicity α x) (rootMultiplicity α y)≤rootMultiplicity α (x-y):=
   (le_rootMultiplicity_iff h).mpr (dvd_sub ((le_rootMultiplicity_iff hx').mp (min_le_left ..))
    ((le_rootMultiplicity_iff hy').mp (min_le_right ..)))
  have hh:=Nat.mul_le_mul_left v hl
  rcases le_total (rootMultiplicity α x) (rootMultiplicity α y) with he|he
  · rw[min_eq_left he] at hh
    exact(hx hx').trans (by exact_mod_cast hh)
  rw[min_eq_right he] at hh
  specialize hx hx'
  specialize hy hy'
  omega

def weight(P:Biv k):=P.support.sup fun i=>(P.coeff i).natDegree+131071*i

theorem weight_le:weight P≤z↔top P z:=by
 simp only[weight,Finset.sup_le_iff,mem_support_iff,top]

theorem degree_le(h:P≠0):131071*P.natDegree≤weight P:=by
 have hh:=(weight_le.mp le_rfl:top P (weight P)) _ (show P.coeff P.natDegree≠0 by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h)
 omega

theorem weight_mul(hp:P≠0)(hq:Q≠0):
  weight P+weight Q≤weight (P*Q):=by
 have h:low (highGauge k) (-131071) (P*Q) (-(weight (P*Q):ℤ)):=by
  intro i hi
  have:=(weight_le.mp le_rfl:top (P*Q) (weight (P*Q))) i hi
  simp only[highGauge]
  omega
 obtain⟨i,hi,he⟩:=P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
  (fun i=>(P.coeff i).natDegree+131071*i)
 obtain⟨j,hj,hf⟩:=Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
  (fun i=>(Q.coeff i).natDegree+131071*i)
 have hs:=split_low _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
 simp only[highGauge] at hs
 unfold weight at hs
 unfold weight
 rw[he,hf]
 omega

variable(K':Type)[Field K'][Algebra (Polynomial k) K'][IsFractionRing (Polynomial k) K']
local notation "φ" => algebraMap (Polynomial k) K'

theorem prim(hp:Irreducible P)(hd:0<P.natDegree):P.IsPrimitive:=by
 refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun x hx=> ?_
 obtain⟨a,ha⟩:=hx
 rcases hp.isUnit_or_isUnit ha with h|h
 · simpa using h.map (evalRingHom (0:Polynomial k))
 have h₁:=natDegree_mul_le (p:=C x) (q:=a)
 rw[←ha,natDegree_C,natDegree_eq_zero_of_isUnit h] at h₁
 omega

variable[CharP K' 2130706433]
include K' in
theorem disc_ne(hg:Irreducible G)(hd:0<G.natDegree)(hu:G.natDegree≤8):
  res G G.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hg hd).irreducible_iff_irreducible_map_fraction_map (K:=K')).mp hg
 have hc:=Aster71.Pool.derivative_regular hm (by rw[natDegree_map_eq_of_injective hi];omega)
 intro he
 have hx:=Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])

def tr(P:Biv k)(f:Polynomial k):Polynomial k:=
 P.coeff (P.natDegree-1)+(P.natDegree:Polynomial k)*P.leadingCoeff*f

theorem tr_eq(hd:0<P.natDegree)(f:Polynomial k):
  (taylor f P).coeff (P.natDegree-1)=tr P f:=by
 have hh:(hasseDeriv (P.natDegree-1) P).natDegree<2:=
  (natDegree_hasseDeriv_le ..).trans_lt (by omega)
 rw[taylor_coeff,eval_eq_sum_range' hh,Finset.sum_range_succ,Finset.sum_range_one]
 simp only[hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,
  Nat.add_comm 1 (P.natDegree-1),Nat.sub_add_cancel hd,coeff_natDegree]
 unfold tr
 rw[←Nat.choose_symm (Nat.sub_le P.natDegree 1),Nat.sub_sub_self hd,Nat.choose_one_right]

theorem tr_deg(hp:P≠0)(hd:0<P.natDegree)(f:Polynomial k)(hf:f.natDegree≤131071):
  (tr P f).natDegree+131071*P.natDegree≤weight P+131071:=by
 have ht:top P (weight P):=weight_le.mp le_rfl
 have h₁:=ht _ (show P.coeff P.natDegree≠0 by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
 rw[coeff_natDegree] at h₁
 have h₂:(P.coeff (P.natDegree-1)).natDegree+131071*(P.natDegree-1)≤weight P:=by
  by_cases he:P.coeff (P.natDegree-1)=0
  · rw[he,natDegree_zero];omega
  exact ht _ he
 unfold tr
 refine le_trans (Nat.add_le_add_right (natDegree_add_le ..) _) ?_
 have h₃:=natDegree_mul_le (p:=(P.natDegree:Polynomial k)) (q:=P.leadingCoeff)
 rw[natDegree_natCast] at h₃
 have h₄:=natDegree_mul_le (p:=(P.natDegree:Polynomial k)*P.leadingCoeff) (q:=f)
 omega

theorem lead_deg(hp:P≠0):
  P.leadingCoeff.natDegree+131071*P.natDegree≤weight P:=by
 have ht:top P (weight P):=weight_le.mp le_rfl
 have h₁:=ht _ (show P.coeff P.natDegree≠0 by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
 rwa[coeff_natDegree] at h₁

def stamp(α:k)(P:Biv k):=rootMultiplicity α P.leadingCoeff

variable{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def Notes(pin msg:ι→k)(P:Biv k):Prop:=
 ∃f:Polynomial k,f.natDegree≤131071∧tr P f≠0 ∧
  178305≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)

theorem total{f:Polynomial k}(hi:Function.Injective pin)(hn:f≠0):
  (∑i,rootMultiplicity (pin i) f)≤f.natDegree:=
 Aster71.Contact.roots_bound hi hn (fun i _=>pow_rootMultiplicity_dvd f (pin i))

theorem receipt(hd:0<G.natDegree)(hn:tr G f≠0){b:ℕ}
  (hl:b≤ stamp α G+1)
  (hh:(Polynomial.X-C α)^b∣(taylor (C β) G).coeff (G.natDegree-1)):
  b≤rootMultiplicity α (tr G f)+(if f.eval α=β then 0 else 1:ℕ):=by
 rw[tr_eq hd] at hh
 let δ:ℕ:=if f.eval α=β then 1 else 0
 have hev:(Polynomial.X-C α)^δ∣f-C β:=by
  unfold δ
  split
  next h=>
   rw[pow_one,dvd_iff_isRoot]
   change eval α (f-C β)=0
   rw[eval_sub,eval_C,h,sub_self]
  rw[pow_zero];exact one_dvd _
 have hv:(Polynomial.X-C α)^(stamp α G+δ)∣tr G f-tr G (C β):=by
  rw[tr,tr,add_sub_add_left_eq_sub,←mul_sub,mul_assoc,pow_add]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_rootMultiplicity_dvd ..) hev) _
 have hs:=dvd_add ((pow_dvd_pow _ (min_le_right b _)).trans hv)
  ((pow_dvd_pow _ (min_le_left b (stamp α G+δ))).trans hh)
 rw[sub_add_cancel] at hs
 have ht:=(le_rootMultiplicity_iff hn).mpr hs
 unfold δ at ht
 split_ifs at ht ⊢<;>omega

def toll(α β:k)(G:Biv k)(f:Polynomial k):=
 rootMultiplicity α (tr G f)+(if f.eval α=β then 0 else 1:ℕ)

theorem toll_sum(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:G≠0)(hd:0<G.natDegree)(hf:f.natDegree≤131071)(hn:tr G f≠0)
  (hm:178305≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)):
  (∑i,toll (pin i) (msg i) G f)+131071*G.natDegree≤weight G+214910:=by
 have h₀:(∑i,if f.eval (pin i)=msg i then 0 else 1:ℕ) +
   (∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)=262144:=by
  rw[←sum_add_distrib]
  calc
   _= ∑_i:ι,(1:ℕ):=by refine sum_congr rfl fun i _=> ?_;split<;>rfl
   _=_:=by simp[hc]
 have he:=total hi hn
 have hh:=tr_deg hg hd f hf
 unfold toll
 rw[sum_add_distrib]
 omega


end
end
section
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
section
/-- Minimum order after translating the second variable by the received value. -/
def level(α β:k)(v:ℕ)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i}

theorem level_le(h:(taylor (C β) P).coeff i≠0)(α:k)(v:ℕ):
  level α β v P≤v*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=
 Nat.sInf_le ⟨i,h,rfl⟩

theorem attained(hp:P≠0)(α β:k)(v:ℕ):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   level α β v P=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i})
 exact⟨_,_,hi,rfl⟩

theorem level_mul(hp:P≠0)(hq:Q≠0)(α β:k)(v:ℕ):
  level α β v (P*Q)≤level α β v P+level α β v Q:=by
 obtain⟨i,hi,he⟩:=attained hp α β v
 obtain⟨j,hj,hf⟩:=attained hq α β v
 have hl:low (localGauge α v) 1 (taylor (C β) P*taylor (C β) Q)
   (level α β v (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[localGauge,one_mul]
  exact_mod_cast level_le hb α v
 have hx:=split_low _ _ hl i j hi hj
 simp only[localGauge,one_mul] at hx
 omega

theorem level_cap(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 2 P≤P.natDegree:=by
 by_contra! h
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 2
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega

theorem level_shape(hp:P≠0)(α β:k):
  level α β 1 P≤level α β 2 P∧level α β 2 P≤2*level α β 1 P:=by
 obtain⟨i,hi,he⟩:=attained hp α β 1
 obtain⟨j,hj,hf⟩:=attained hp α β 2
 have:=level_le hi α 2
 have:=level_le hj α 1
 omega

theorem level_dvd(hh:h≤level α β 2 G)(hr:r≤level α β 1 G)
  (hi:b=0∨2*(b-1)+i<h∨b-1+i<r):
  (Polynomial.X-C α)^b∣(taylor (C β) G).coeff i:=by
 by_cases hx:(taylor (C β) G).coeff i=0
 · rw[hx];exact dvd_zero _
 have:=level_le hx α 2
 have:=level_le hx α 1
 exact(le_rootMultiplicity_iff hx).mp (by omega)

theorem max_toll(hd:0<G.natDegree)(hn:tr G f≠0)
  (hh:G.natDegree≤level α β 2 G):1≤toll α β G f:=
 receipt hd hn (Nat.succ_pos _) (level_dvd hh le_rfl (by omega))

theorem level_row{w R S:List ℕ}(hh:h≤level α β 2 G)(hr:r≤level α β 1 G)
  (hd:G.natDegree=d)(hn:res G G.natDegree≠0)
  (hw:∀i:Fin (d+1),let b:=w.getD i.val 0
     b=0∨2*(b-1)+i.val<h∨b-1+i.val<r)
  (hv:valid d b w R S):
  b≤rootMultiplicity α (res G G.natDegree):=by
 apply(le_rootMultiplicity_iff hn).mpr
 rw[hd,←move hd (C β)]
 exact res_low (fun i hi=>level_dvd hh hr (hw ⟨i,by omega⟩)) hv

/-- Each linear factor pays through its trace. Higher degree irreducible factors
also pay through the resultant with their derivative. -/
def effort(α β:k)(G:Biv k):=81*level α β 2 G+79*level α β 1 G

end
section
theorem cost_1(hg:Irreducible G)(hd:G.natDegree=1)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤0+160*toll α β G f+0*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 omega

theorem cost_2(hg:Irreducible G)(hd:G.natDegree=2)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤160+2*toll α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   by_cases r1:1≤level α β 1 G
   · have hx:1≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
       Kq Kq
     omega
   omega
 omega

theorem cost_3(hg:Irreducible G)(hd:G.natDegree=3)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  3*effort α β G≤802+164*toll α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   omega
 omega

theorem cost_4(hg:Irreducible G)(hd:G.natDegree=4)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤320+52*toll α β G f+27*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega

theorem cost_5(hg:Irreducible G)(hd:G.natDegree=5)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  3*effort α β G≤1130+6*toll α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,1,0,0,0]) (R:=[2,1,1,0,0,0,0,0,0]) (S:=[1,0,0,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega

theorem cost_6(hg:Irreducible G)(hd:G.natDegree=6)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤461+21*toll α β G f+20*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,2,1,1,0,0,0]) (R:=[3,2,2,1,1,0,0,0,0,0,0]) (S:=[1,1,0,0,0,0,1,0,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   omega
 omega

theorem cost_7(hg:Irreducible G)(hd:G.natDegree=7)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  13*effort α β G≤6722+0*toll α β G f+241*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,0,1,0,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   omega
 omega

theorem cost_8(hg:Irreducible G)(hd:G.natDegree=8)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤578+1*toll α β G f+16*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,0,1,1,0,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   omega
 omega

end
section
theorem constant_effort(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0):
  (∑i,effort (pin i) (msg i) P)≤2797489*P.natDegree+241*weight P:=by
 have hh (i:ι):effort (pin i) (msg i) P ≤
   241*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=level_le ht (pin i) 1
  have h₂:=level_le ht (pin i) 2
  rw[hc] at h₁ h₂
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  unfold effort
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 have:=total hi (leadingCoeff_ne_zero.mpr hp)
 have:=lead_deg hp
 omega

variable(K':Type)[Field K'][Algebra (Polynomial k) K'][IsFractionRing (Polynomial k) K']
 [CharP K' 2130706433]

include K' in
theorem irreducible_effort(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:Irreducible G)(hu:G.natDegree≤8)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F):
  (∑i,effort (pin i) (msg i) G)≤2797489*G.natDegree+241*weight G:=by
 by_cases hz:G.natDegree=0
 · exact constant_effort hi hg.ne_zero hz
 have hd:0<G.natDegree:=by omega
 have hv:=disc_ne K' hg hd hu
 obtain⟨f,hf,ht,hm⟩:=hn G hg.ne_zero hd hu
 have h₁:=toll_sum hi hc hg.ne_zero hd hf ht hm
 have h₂:=(total hi hv).trans (res_high (weight_le.mp le_rfl:top G (weight G)) hd hu
  (degree_le hg.ne_zero))
 have h₃:=degree_le hg.ne_zero
 have cases:G.natDegree=1∨G.natDegree=2∨G.natDegree=3∨G.natDegree=4 ∨
   G.natDegree=5∨G.natDegree=6∨G.natDegree=7∨G.natDegree=8:=by omega
 rcases cases with h|h|h|h|h|h|h|h
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_1 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_2 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_3 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_4 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_5 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_6 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_7 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_8 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega

include K' in
theorem effort_bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤8)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F):
  (∑i,effort (pin i) (msg i) P)≤2797489*P.natDegree+241*weight P:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu'=>exact constant_effort hi hp (natDegree_eq_zero_of_isUnit hu')
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hu ⊢
  have h₁:=irreducible_effort K' hi hc hG (by omega) hn
  have h₂:=ih hP (by omega)
  have h₃:=weight_mul hG.ne_zero hP
  have h₄:(∑i,effort (pin i) (msg i) (G*P)) ≤
    (∑i,effort (pin i) (msg i) G)+(∑i,effort (pin i) (msg i) P):=by
   rw[←sum_add_distrib]
   refine sum_le_sum fun i _=> ?_
   have:=level_mul hG.ne_zero hP (pin i) (msg i) 1
   have:=level_mul hG.ne_zero hP (pin i) (msg i) 2
   unfold effort
   omega
  omega

end
end
end Scalar7109.Discs
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
theorem projection_checked:trials.all checkProjection=true:=Kq
def primary0:List (List Window):=[
 [⟨17,28,640,1080,429826551,1,1⟩,⟨29,97,1120,3840,809355814,1,1⟩],
 [⟨14,44,520,1720,761013192,1,1⟩,⟨45,97,1760,3840,1138497352,1,1⟩],
 [⟨8,11,280,400,269870294,1,1⟩,⟨12,82,440,3240,1353111225,1,1⟩,⟨83,97,3280,3840,1476091010,1,1⟩],
 [⟨2,14,231,520,804783671,1,1⟩,⟨15,97,560,3840,1826101349,1,1⟩],
 [⟨3,38,297,1480,1593345175,1,1⟩,⟨39,97,1520,3840,2191791853,1,1⟩],
 [⟨3,46,363,1800,2050095508,1,1⟩,⟨47,97,1840,3840,2575998957,1,1⟩],
 [⟨3,49,429,1920,2430749515,1,1⟩,⟨50,97,1960,3840,2981208089,1,1⟩],
 [⟨4,55,495,2160,2934118257,1,1⟩,⟨56,97,2200,3840,3409586267,1,1⟩],
 [⟨4,53,561,2080,3224906023,1,1⟩,⟨54,97,2120,3840,3863005999,1,1⟩],
 [⟨4,51,627,2000,3510106426,1,1⟩,⟨52,97,2040,3840,4343069096,1,1⟩],
 [⟨5,53,693,2080,3967977202,1,1⟩,⟨54,97,2120,3840,4851131795,1,1⟩],
 [⟨5,49,759,1920,4159493557,1,1⟩,⟨50,97,1960,3840,5388330631,1,1⟩],
 [⟨5,46,825,1800,4372592079,1,1⟩,⟨47,97,1840,3840,5955608001,1,1⟩],
 [⟨6,47,891,1840,4817084684,1,1⟩,⟨48,97,1880,3840,6553736545,1,1⟩],
 [⟨6,44,957,1720,5003910964,1,1⟩,⟨45,97,1760,3840,7183341696,1,1⟩],
 [⟨6,41,1023,1600,5158383009,1,1⟩,⟨42,97,1640,3840,7844922048,1,1⟩],
 [⟨7,41,1089,1600,5540580378,1,1⟩,⟨42,97,1640,3840,8538867422,1,1⟩],
 [⟨7,41,1155,1600,5934268987,1,1⟩,⟨42,97,1640,3840,9284567922,1,1⟩],
 [⟨7,43,1221,1680,6547779017,1,1⟩,⟨44,97,1720,3840,10085589019,1,1⟩],
 [⟨8,49,1287,1920,7657678688,1,1⟩,⟨50,97,1960,3840,10817476923,1,1⟩],
 [⟨8,50,1353,1960,8284937238,1,1⟩,⟨51,97,2000,3840,11643113843,1,1⟩],
 [⟨8,52,1419,2040,9079532689,1,1⟩,⟨53,97,2080,3840,12501914729,1,1⟩],
 [⟨9,57,1485,2240,10358881180,1,1⟩,⟨58,97,2280,3840,13393880112,1,1⟩],
 [⟨9,58,1551,2280,11154056116,1,1⟩,⟨59,97,2320,3840,14318974279,1,1⟩],
 [⟨9,59,1617,2320,11992008001,1,1⟩,⟨60,97,2360,3840,15277130295,1,1⟩],
 [⟨10,64,1683,2520,13584238914,1,1⟩,⟨65,97,2560,3840,16268254225,1,1⟩],
 [⟨10,63,1749,2480,14183014205,1,1⟩,⟨64,97,2520,3840,17292228667,1,1⟩],
 [⟨10,72,1815,2840,18957049323,1,1⟩,⟨73,97,2880,3840,20542634362,1,1⟩],
 [⟨11,76,1881,3000,20952387379,1,1⟩,⟨77,97,3040,3840,21737135489,1,1⟩],
 [⟨11,76,1947,3000,22085227950,1,1⟩,⟨77,97,3040,3840,22966718835,1,1⟩],
 [⟨11,75,2013,2960,22977070942,1,1⟩,⟨76,97,3000,3840,24231206391,1,1⟩],
 [⟨12,78,2079,3080,25016004221,1,1⟩,⟨79,97,3120,3840,25530403904,1,1⟩],
 [⟨12,76,2145,3000,25661816327,1,1⟩,⟨77,97,3040,3840,26944749455,1,1⟩],
 [⟨12,73,2211,2880,25941198178,1,1⟩,⟨74,97,2920,3840,29333965729,1,1⟩],
 [⟨13,74,2277,2920,27506712123,1,1⟩,⟨75,97,2960,3840,31035046193,1,1⟩],
 [⟨13,69,2343,2720,26966222455,1,1⟩,⟨70,97,2760,3840,34181944153,1,1⟩],
 [⟨13,64,2409,2520,26253068245,1,1⟩,⟨65,97,2560,3840,37690462042,1,1⟩]]
def primary1:List (List Window):=[
 [⟨1,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨7,48,0,0,0,0,0⟩]]
theorem scan_primary:scans primary primary0 primary1=true:=Kq

def backup0:List (List Window):=[
 [⟨1,11,33,400,137599947,4,1⟩,⟨12,95,440,3760,629918221,1,1⟩],
 [⟨2,70,99,2760,907601759,4,1⟩,⟨71,95,2800,3760,889260387,1,1⟩],
 [⟨2,95,165,3760,1384246731,4,1⟩],
 [⟨2,95,231,3760,1724632531,4,1⟩],
 [⟨3,95,297,3760,2087285360,1,1⟩],
 [⟨3,95,363,3760,2475836342,4,1⟩],
 [⟨3,95,429,3760,2893332287,4,1⟩],
 [⟨4,95,495,3760,3342296032,4,1⟩],
 [⟨4,95,561,3760,3824786502,4,1⟩],
 [⟨4,95,627,3760,4342460142,4,1⟩],
 [⟨5,95,693,3760,4896630794,4,1⟩],
 [⟨5,95,759,3760,5488325166,4,1⟩],
 [⟨5,95,825,3760,6118332134,4,1⟩],
 [⟨6,95,891,3760,6787245219,4,1⟩],
 [⟨6,95,957,3760,7495498336,5,1⟩],
 [⟨6,93,1023,3680,8102055372,5,1⟩,⟨94,95,3720,3760,6903688270,1,1⟩],
 [⟨7,92,1089,3640,8794301389,5,1⟩,⟨93,95,3680,3760,7563404843,1,1⟩],
 [⟨7,87,1155,3440,9156727238,5,1⟩,⟨88,95,3480,3760,8256581948,1,1⟩],
 [⟨7,82,1221,3240,9464541569,5,1⟩,⟨83,95,3280,3760,8983254224,1,1⟩],
 [⟨8,83,1287,3280,10352226291,5,1⟩,⟨84,95,3320,3760,9743407940,1,1⟩],
 [⟨8,80,1353,3160,10824950239,5,1⟩,⟨81,95,3200,3760,10536989526,1,1⟩],
 [⟨8,78,1419,3080,11394767891,6,1⟩,⟨79,95,3120,3760,11363912393,1,1⟩],
 [⟨9,81,1485,3200,12647834895,6,1⟩,⟨82,95,3240,3760,12224062421,1,1⟩],
 [⟨9,80,1551,3160,13398361459,6,1⟩,⟨81,95,3200,3760,13117302354,1,1⟩],
 [⟨9,81,1617,3200,14483105746,7,1⟩,⟨82,95,3240,3760,14043475337,1,1⟩],
 [⟨10,91,1683,3600,17209510349,7,1⟩,⟨92,95,3640,3760,15002407771,1,1⟩],
 [⟨10,87,1749,3440,17582636419,8,1⟩,⟨88,95,3480,3760,15993911616,1,1⟩],
 [⟨10,95,1815,3760,22580962766,7,1⟩],
 [⟨11,95,1881,3760,23960523278,7,1⟩],
 [⟨11,95,1947,3760,25381554964,8,1⟩],
 [⟨11,95,2013,3760,26843774167,9,1⟩],
 [⟨12,95,2079,3760,28346884878,9,1⟩],
 [⟨12,95,2145,3760,29890579864,10,1⟩],
 [⟨12,89,2211,3520,29531634562,10,1⟩,⟨90,95,3560,3760,26359335412,1,1⟩]]
def backup1:List (List Window):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨6,47,0,0,0,0,0⟩],
 [⟨6,47,957,1840,3419048050,4,1⟩],
 [⟨6,47,1023,1840,3708090934,1,1⟩]]
theorem scan_backup:scans backup backup0 backup1=true:=Kq

def corner0:List (List Window):=[
 [⟨1,13,33,480,207128631,4,1⟩,⟨14,89,520,3520,468173016,1,1⟩],
 [⟨2,89,99,3520,793683496,4,1⟩],
 [⟨2,89,165,3520,1043488028,1,1⟩],
 [⟨2,89,231,3520,1313906224,1,1⟩],
 [⟨3,89,297,3520,1609314506,1,1⟩],
 [⟨3,89,363,3520,1933207129,4,1⟩],
 [⟨3,89,429,3520,2288320754,4,1⟩],
 [⟨4,89,495,3520,2676753818,4,1⟩],
 [⟨4,89,561,3520,3100082740,4,1⟩],
 [⟨4,89,627,3520,3559467584,4,1⟩],
 [⟨5,89,693,3520,4055742362,4,1⟩],
 [⟨5,89,759,3520,4589488787,4,1⟩],
 [⟨5,89,825,3520,5161094634,4,1⟩],
 [⟨6,89,891,3520,5770798943,5,1⟩],
 [⟨6,89,957,3520,6418726573,5,1⟩],
 [⟨6,89,1023,3520,7104914390,5,1⟩],
 [⟨7,89,1089,3520,7829331050,5,1⟩],
 [⟨7,89,1155,3520,8591891915,5,1⟩],
 [⟨7,88,1221,3480,9296169750,6,1⟩,⟨89,89,3520,3520,7866016879,6,6⟩],
 [⟨8,89,1287,3520,10230906089,6,6⟩],
 [⟨8,89,1353,3520,11107012029,6,6⟩],
 [⟨8,89,1419,3520,12020578845,7,7⟩],
 [⟨9,89,1485,3520,12971378930,7,7⟩],
 [⟨9,89,1551,3520,13959169275,7,7⟩],
 [⟨9,89,1617,3520,14983693707,8,7⟩],
 [⟨10,89,1683,3520,16044684635,8,7⟩],
 [⟨10,89,1749,3520,17141864410,9,8⟩],
 [⟨10,89,1815,3520,20193351891,8,1⟩],
 [⟨11,89,1881,3520,21470432154,8,1⟩],
 [⟨11,89,1947,3520,22785985565,9,1⟩],
 [⟨11,89,2013,3520,24139681997,10,1⟩],
 [⟨12,89,2079,3520,25531183128,11,1⟩],
 [⟨12,89,2145,3520,26960142932,12,7⟩],
 [⟨12,89,2211,3520,28426208063,14,7⟩]]
def corner1:List (List Window):=[
 [⟨1,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨5,44,0,0,0,0,0⟩],
 [⟨5,44,759,1720,2084926735,1,1⟩],
 [⟨5,44,825,1720,2304705990,1,1⟩],
 [⟨6,44,891,1720,2535727909,1,1⟩],
 [⟨6,44,957,1720,2778055064,1,1⟩],
 [⟨6,44,1023,1720,3031697270,1,1⟩]]
theorem scan_corner:scans corner corner0 corner1=true:=Kq

def sixth0:List (List Window):=[
 [⟨1,25,33,960,156231800,4,1⟩,⟨26,92,1000,3640,456994148,1,1⟩],
 [⟨2,92,99,3640,776117264,4,1⟩],
 [⟨2,92,165,3640,1023130709,1,1⟩],
 [⟨2,92,231,3640,1292528158,1,1⟩],
 [⟨3,92,297,3640,1588908051,1,1⟩],
 [⟨3,92,363,3640,1915878509,4,1⟩],
 [⟨3,92,429,3640,2276208742,4,1⟩],
 [⟨4,92,495,3640,2671976435,4,1⟩],
 [⟨4,92,561,3640,3104707159,4,1⟩],
 [⟨4,92,627,3640,3575496661,4,5⟩],
 [⟨5,92,693,3640,4085111809,4,5⟩],
 [⟨5,92,759,3640,4634070424,5,5⟩],
 [⟨5,92,825,3640,5222702646,5,5⟩],
 [⟨6,90,891,3560,5742556556,5,1⟩,⟨91,92,3600,3640,4900267412,1,5⟩],
 [⟨6,84,957,3320,6025810875,5,1⟩,⟨85,92,3360,3640,5460072408,1,5⟩],
 [⟨6,78,1023,3080,6253197035,5,1⟩,⟨79,92,3120,3640,6053330706,1,5⟩],
 [⟨7,80,1089,3160,7040347914,5,1⟩,⟨81,92,3200,3640,6679990959,1,5⟩],
 [⟨7,77,1155,3040,7461118410,6,1⟩,⟨78,92,3080,3640,7339961601,1,6⟩],
 [⟨7,76,1221,3000,8051820898,6,1⟩,⟨77,92,3040,3640,8033119631,1,6⟩],
 [⟨8,83,1287,3280,9503906523,6,1⟩,⟨84,92,3320,3640,8759317169,1,6⟩],
 [⟨8,87,1353,3440,10782882031,7,1⟩,⟨88,92,3480,3640,9518386374,5,6⟩],
 [⟨8,87,1419,3440,11673815848,7,1⟩,⟨88,92,3480,3640,10310143146,6,6⟩],
 [⟨9,92,1485,3640,13295093138,8,6⟩],
 [⟨9,91,1551,3600,14167123253,9,6⟩,⟨92,92,3640,3640,11990917899,6,6⟩],
 [⟨9,87,1617,3440,14563276941,9,6⟩,⟨88,92,3480,3640,12879508491,6,6⟩],
 [⟨10,90,1683,3560,16125854882,10,6⟩,⟨91,92,3600,3640,13799934774,6,6⟩],
 [⟨10,82,1749,3240,15720201096,11,1⟩,⟨83,92,3280,3640,14751962359,6,7⟩],
 [⟨10,92,1815,3640,20735432426,10,1⟩],
 [⟨11,92,1881,3640,22058831391,11,1⟩],
 [⟨11,89,1947,3520,22660869233,12,1⟩,⟨90,92,3560,3640,19615817441,1,6⟩],
 [⟨11,77,2013,3040,20764739413,13,1⟩,⟨78,92,3080,3640,20791143074,1,6⟩],
 [⟨12,70,2079,2760,19927981237,14,1⟩,⟨71,92,2800,3640,22635337831,1,6⟩],
 [⟨12,51,2145,2145,15840923393,15,1⟩,⟨52,92,2145,3640,27750772879,8,6⟩]]
def sixth1:List (List Window):=[
 [⟨1,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨5,46,693,1800,1880965210,1,1⟩],
 [⟨5,46,759,1800,2095338733,4,1⟩],
 [⟨5,46,825,1800,2321748615,4,1⟩],
 [⟨6,46,891,1800,2560312132,1,1⟩],
 [⟨6,46,957,1800,2811083868,1,1⟩]]
theorem scan_sixth:scans sixth sixth0 sixth1=true:=Kq

def medium0:List (List Window):=[
 [⟨1,13,33,480,222036920,4,1⟩,⟨14,93,520,3680,512967853,1,1⟩],
 [⟨2,93,99,3680,868393385,4,1⟩],
 [⟨2,93,165,3680,1139374963,1,1⟩],
 [⟨2,93,231,3680,1431057832,1,1⟩],
 [⟨3,93,297,3680,1747967018,1,1⟩],
 [⟨3,93,363,3680,2093768112,4,1⟩],
 [⟨3,93,429,3680,2471381589,4,1⟩],
 [⟨4,93,495,3680,2883089603,4,1⟩],
 [⟨4,93,561,3680,3330642232,4,1⟩],
 [⟨4,93,627,3680,3815356992,4,1⟩],
 [⟨5,93,693,3680,4338206409,4,1⟩],
 [⟨5,93,759,3680,4899891484,4,1⟩],
 [⟨5,93,825,3680,5500901246,5,1⟩],
 [⟨6,93,891,3680,6141559912,5,1⟩],
 [⟨6,93,957,3680,6822063636,5,1⟩],
 [⟨6,88,1023,3480,7193158727,5,1⟩,⟨89,93,3520,3680,6316709027,1,1⟩],
 [⟨7,88,1089,3480,7911847889,5,1⟩,⟨89,93,3520,3680,6953534077,1,1⟩],
 [⟨7,84,1155,3320,8319533562,5,1⟩,⟨85,93,3360,3680,7623789019,1,1⟩],
 [⟨7,81,1221,3200,8786154025,5,1⟩,⟨82,93,3240,3680,8327397312,1,1⟩],
 [⟨8,85,1287,3360,9973037170,6,1⟩,⟨86,93,3400,3680,9064249891,1,1⟩],
 [⟨8,85,1353,3360,10809565601,6,1⟩,⟨86,93,3400,3680,9834211439,1,1⟩],
 [⟨8,86,1419,3400,11808905035,6,1⟩,⟨87,93,3440,3680,10637125204,1,1⟩],
 [⟨9,93,1485,3680,13699193925,7,1⟩],
 [⟨9,93,1551,3680,14735969533,8,1⟩],
 [⟨9,93,1617,3680,15811416683,8,1⟩],
 [⟨10,93,1683,3680,16925281508,9,1⟩],
 [⟨10,93,1749,3680,18077298907,9,1⟩],
 [⟨10,93,1815,3680,21310254794,8,1⟩],
 [⟨11,93,1881,3680,22651782037,9,1⟩],
 [⟨11,93,1947,3680,24033945404,9,1⟩],
 [⟨11,93,2013,3680,25456427242,10,1⟩],
 [⟨12,93,2079,3680,26918901163,11,1⟩],
 [⟨12,92,2145,3640,28115270357,13,1⟩,⟨93,93,3680,3680,23802079224,1,1⟩]]
def medium1:List (List Window):=[
 [⟨1,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨5,46,0,0,0,0,0⟩],
 [⟨5,46,759,1800,2249794939,1,1⟩],
 [⟨5,46,825,1800,2483363555,4,1⟩],
 [⟨6,46,891,1800,2728610289,1,1⟩],
 [⟨6,46,957,1800,2985635451,1,1⟩]]
theorem scan_medium:scans medium medium0 medium1=true:=Kq

def fifth0:List (List Window):=[
 [⟨1,25,33,960,158484176,4,1⟩,⟨26,95,1000,3760,471184001,1,1⟩],
 [⟨2,95,99,3760,800228997,4,1⟩],
 [⟨2,95,165,3760,1054983842,4,1⟩],
 [⟨2,95,231,3760,1332900201,4,1⟩],
 [⟨3,95,297,3760,1638739683,4,1⟩],
 [⟨3,95,363,3760,1976239068,4,1⟩],
 [⟨3,95,429,3760,2348266963,4,1⟩],
 [⟨4,95,495,3760,2756976596,4,1⟩],
 [⟨4,95,561,3760,3203950368,4,1⟩],
 [⟨4,95,627,3760,3690326604,4,1⟩],
 [⟨5,95,693,3760,4216904106,4,1⟩],
 [⟨5,95,759,3760,4784224798,5,1⟩],
 [⟨5,86,825,3400,4965126605,5,1⟩,⟨87,95,3440,3760,3089769905,7,10⟩],
 [⟨6,85,891,3360,5498600958,5,1⟩,⟨86,95,3400,3760,3491172639,6,10⟩],
 [⟨6,78,957,3080,5683089352,5,1⟩,⟨79,95,3120,3760,5639128373,1,1⟩],
 [⟨6,73,1023,2880,5933020018,5,1⟩,⟨74,95,2920,3760,6252577015,1,1⟩],
 [⟨7,75,1089,2960,6679105324,5,1⟩,⟨76,95,3000,3760,6900650207,1,1⟩],
 [⟨7,71,1155,2800,6968848283,6,1⟩,⟨72,95,2840,3760,7583261608,1,1⟩],
 [⟨7,69,1221,2720,7407437394,6,1⟩,⟨70,95,2760,3760,8300292746,1,1⟩],
 [⟨8,75,1287,2960,8685008187,6,1⟩,⟨76,95,3000,3760,9051599781,1,1⟩],
 [⟨8,77,1353,3040,9648304193,7,1⟩,⟨78,95,3080,3760,9837018562,1,5⟩],
 [⟨8,78,1419,3080,10558113891,7,1⟩,⟨79,95,3120,3760,10656368452,1,5⟩],
 [⟨9,81,1485,3200,11799534627,8,1⟩,⟨82,95,3240,3760,8279488972,7,9⟩],
 [⟨9,78,1551,3080,12239518815,9,1⟩,⟨79,95,3120,3760,12396073212,1,5⟩],
 [⟨9,74,1617,2920,12474667206,9,1⟩,⟨75,95,2960,3760,13316007107,1,5⟩],
 [⟨10,74,1683,2920,13341523643,10,1⟩,⟨75,95,2960,3760,14269033144,1,5⟩],
 [⟨10,66,1749,2600,12721049653,11,1⟩,⟨67,95,2640,3760,15254920156,1,5⟩],
 [⟨10,80,1815,3160,18115142748,10,1⟩,⟨81,95,3200,3760,11826897801,9,11⟩],
 [⟨11,80,1881,3160,19250087281,11,1⟩,⟨81,95,3200,3760,12609779559,9,11⟩],
 [⟨11,69,1947,2720,17625190562,12,1⟩,⟨70,95,2760,3760,20347546362,1,1⟩],
 [⟨11,56,2013,2200,15117318311,13,1⟩,⟨57,95,2240,3760,24344281487,1,1⟩],
 [⟨12,41,2079,2079,13642511128,14,1⟩,⟨42,95,2079,3760,27175538048,8,1⟩]]
def fifth1:List (List Window):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,693,1840,1926915307,4,1⟩],
 [⟨5,47,759,1840,2146392312,4,1⟩],
 [⟨5,47,825,1840,2378208540,4,1⟩],
 [⟨6,47,891,1840,2622492661,4,1⟩],
 [⟨6,47,957,1840,2879309387,4,1⟩]]
theorem scan_fifth:scans fifth fifth0 fifth1=true:=Kq

def thirdBand0:List (List Window):=[
 [⟨1,17,33,640,225840771,4,1⟩,⟨18,86,680,3400,435395782,1,1⟩],
 [⟨2,86,99,3400,739029725,4,1⟩],
 [⟨2,86,165,3400,973364463,1,4⟩],
 [⟨2,86,231,3400,1228256386,1,4⟩],
 [⟨3,86,297,3400,1507962926,1,4⟩],
 [⟨3,86,363,3400,1815840487,1,1⟩],
 [⟨3,86,429,3400,2154479059,4,1⟩],
 [⟨4,86,495,3400,2525832420,4,1⟩],
 [⟨4,86,561,3400,2931342284,4,1⟩],
 [⟨4,86,627,3400,3372048420,4,1⟩],
 [⟨5,86,693,3400,3848680543,4,1⟩],
 [⟨5,86,759,3400,4361731753,4,1⟩],
 [⟨5,86,825,3400,4911515516,4,5⟩],
 [⟨6,86,891,3400,5498209042,4,6⟩],
 [⟨6,86,957,3400,6121885917,5,6⟩],
 [⟨6,86,1023,3400,6782540501,5,6⟩],
 [⟨7,86,1089,3400,7480106120,5,6⟩],
 [⟨7,86,1155,3400,8214468636,5,6⟩],
 [⟨7,86,1221,3400,8985476587,5,6⟩],
 [⟨8,86,1287,3400,9792948791,6,6⟩],
 [⟨8,86,1353,3400,10636680072,6,6⟩],
 [⟨8,86,1419,3400,11516445589,6,6⟩],
 [⟨9,86,1485,3400,12432004131,6,6⟩],
 [⟨9,86,1551,3400,13383100628,7,6⟩],
 [⟨9,86,1617,3400,14369468079,7,6⟩],
 [⟨10,86,1683,3400,15390829038,7,6⟩],
 [⟨10,86,1749,3400,16446896760,8,7⟩],
 [⟨10,86,1815,3400,19364130441,7,1⟩],
 [⟨11,86,1881,3400,20592891669,7,1⟩],
 [⟨11,86,1947,3400,21858492755,8,1⟩],
 [⟨11,86,2013,3400,23160594293,8,1⟩],
 [⟨12,86,2079,3400,24498849003,9,1⟩],
 [⟨12,86,2145,3400,25872902131,9,6⟩],
 [⟨12,86,2211,3400,27282391761,10,6⟩]]
def thirdBand1:List (List Window):=[
 [⟨1,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨2,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨3,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨4,43,0,0,0,0,0⟩],
 [⟨5,43,693,1680,1779507947,1,1⟩],
 [⟨5,43,759,1680,1980411067,1,1⟩],
 [⟨5,43,825,1680,2192309058,1,1⟩],
 [⟨6,43,891,1680,2415297473,1,1⟩],
 [⟨6,43,957,1680,2649412383,1,1⟩],
 [⟨6,43,1023,1680,2894638924,1,1⟩]]
theorem scan_thirdBand:scans thirdBand thirdBand0 thirdBand1=true:=Kq

def upperFourth0:List (List Window):=[
 [⟨1,31,33,1200,174628533,4,1⟩,⟨32,88,1240,3480,446766691,1,1⟩],
 [⟨2,88,99,3480,758241431,4,1⟩],
 [⟨2,88,165,3480,998525988,1,1⟩],
 [⟨2,88,231,3480,1259808988,1,1⟩],
 [⟨3,88,297,3480,1546452455,1,1⟩],
 [⟨3,88,363,3480,1861900161,1,1⟩],
 [⟨3,88,429,3480,2208813972,4,1⟩],
 [⟨4,88,495,3480,2589205839,4,1⟩],
 [⟨4,88,561,3480,3004563965,4,1⟩],
 [⟨4,88,627,3480,3455964952,4,1⟩],
 [⟨5,88,693,3480,3944167592,4,1⟩],
 [⟨5,88,759,3480,4469687940,4,1⟩],
 [⟨5,88,825,3480,5032857652,4,1⟩],
 [⟨6,88,891,3480,5633868457,4,1⟩],
 [⟨6,88,957,3480,6272805647,5,1⟩],
 [⟨6,88,1023,3480,6949673142,5,1⟩],
 [⟨7,88,1089,3480,7664412194,5,1⟩],
 [⟨7,88,1155,3480,8416915354,5,1⟩],
 [⟨7,88,1221,3480,9207036911,5,1⟩],
 [⟨8,88,1287,3480,10034600732,6,1⟩],
 [⟨8,88,1353,3480,10899406163,6,1⟩],
 [⟨8,88,1419,3480,11801232500,6,1⟩],
 [⟨9,88,1485,3480,12739842388,6,1⟩],
 [⟨9,88,1551,3480,13714984414,7,1⟩],
 [⟨9,88,1617,3480,14726395110,7,1⟩],
 [⟨10,88,1683,3480,15773800482,7,5⟩],
 [⟨10,88,1749,3480,16856917204,8,5⟩],
 [⟨10,88,1815,3480,19848066498,7,1⟩],
 [⟨11,88,1881,3480,21108567705,8,1⟩],
 [⟨11,88,1947,3480,22407014399,8,1⟩],
 [⟨11,29,2315,2315,7428552033,28,8⟩,⟨30,88,2013,3480,15699291232,19,11⟩],
 [⟨12,31,2475,2475,8276948165,32,8⟩,⟨32,88,2079,3480,16635815572,24,11⟩],
 [⟨12,30,2682,2682,8997407401,33,9⟩,⟨31,51,2145,2145,10252110738,40,10⟩,⟨52,88,2145,3480,17597637847,14,12⟩]]
def upperFourth1:List (List Window):=[
 [⟨1,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨5,44,693,1720,1824692299,1,1⟩],
 [⟨5,44,759,1720,2030663085,1,1⟩],
 [⟨5,44,825,1720,2247935128,1,1⟩],
 [⟨6,44,891,1720,2476615298,1,1⟩],
 [⟨6,44,957,1720,2716749770,1,1⟩]]
theorem scan_upperFourth:scans upperFourth upperFourth0 upperFourth1=true:=Kq

theorem complete:Complete:=by
 intro W hw
 have hi:=hw
 simp[trials] at hi
 rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact verify_trial projection_checked hw scan_primary
 · exact verify_trial projection_checked hw scan_backup
 · exact verify_trial projection_checked hw scan_corner
 · exact verify_trial projection_checked hw scan_sixth
 · exact verify_trial projection_checked hw scan_medium
 · exact verify_trial projection_checked hw scan_fifth
 · exact verify_trial projection_checked hw scan_thirdBand
 · exact verify_trial projection_checked hw scan_upperFourth

end Scalar7109.Tests
end
end
noncomputable section
namespace Scalar7109.Prism
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset MvPolynomial Aster71 Aster71.Contact Aster71.Bevel Koala73.Geometry.Halyard71
open Scalar7109.Discs
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z:ℕ}
variable{P:Biv k}{H:Form k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
abbrev Col:=ℕ×ℕ×ℕ
def cols:Finset Col:={(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),
  (0,1,0),(1,1,0),(2,1,0),(0,0,1),(1,0,1),(0,2,0)}
def col(x:Shape):Col:=(x 1,x 2,x 3)
def g(j:Col):=j.1+j.2.1+j.2.2
def r(j:Col):=j.2.1+2*j.2.2
def cap(j:Col):=if g j≤2 then 10 else 8

variable{j:Col}{x:Shape}
theorem inside(hw:ord x≤4):col x∈cols:=by
 rw[ord_eq] at hw
 simp only[cols,col,mem_insert,mem_singleton,Prod.mk.injEq]
 omega

theorem stats(hj:j∈cols):r j≤4∧g j+r j≤4:=by
 have h₁:∀j∈cols,r j≤4∧g j+r j≤4:=by decide+kernel
 exact h₁ j hj

structure Box(H:Form k):Prop where
 tag:∀x∈H.support,col x∈cols
 len:∀x∈H.support,x.degree≤cap (col x)

theorem mk_box(hb:H.totalDegree≤10)(hu:Raw.index H=4)(hs:topSlope H≤12)
  (hh:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2):
  Box H:=by
 constructor
 · intro x hx
   have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   exact inside (hw.trans_eq hu)
 intro x hx
 have ht:x.degree ≤10:=(le_totalDegree hx).trans hb
 have he:Finsupp.weight slope x≤topSlope H:=Finset.le_sup (f:=Finsupp.weight slope) hx
 rw[slope_eq] at he
 specialize hh x hx
 unfold cap g col
 split<;>simp only at *<;>omega

def part(H:Form k)(j:Col):Biv k:=
 ∑x∈H.support with col x=j,Polynomial.monomial (x 0) (H.coeff x)
def tagVec(i:ℕ)(j:Col):=vec i j.1 j.2.1 j.2.2

theorem reconstruct(x:Shape):tagVec (x 0) (col x)=x:=by
 ext i
 fin_cases i<;>rfl

theorem part_coeff(i:ℕ)(H:Form k)(j:Col):
  (part H j).coeff i=H.coeff (tagVec i j):=by
 rw[part,Polynomial.finsetSum_coeff,sum_eq_single (tagVec i j)]
 · rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_pos (show tagVec i j 0=i from rfl)]
 · intro x hx hn
   rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg]
   intro hh
   apply hn
   conv=>lhs;rw[←reconstruct x]
   rw[hh,(mem_filter.mp hx).2]
 · intro hn
   have he:tagVec i j∉H.support:=fun h=>hn (mem_filter.mpr ⟨h,rfl⟩)
   rw[notMem_support_iff.mp he,map_zero,Polynomial.coeff_zero]

theorem tag_deg(i:ℕ)(j:Col):(tagVec i j).degree=i+g j:=by
 rw[deg_eq]
 change i+j.1+j.2.1+j.2.2=i+g j
 unfold g;omega

theorem part_size(hb:Box H)(j:Col):(part H j).natDegree≤cap j-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[part_coeff]
 by_contra hn
 have he:=hb.len _ (mem_support_iff.mpr hn)
 rw[tag_deg] at he
 change i+g j≤cap j at he
 omega

variable{B:ℕ}

theorem part_limit(hb:H.totalDegree=B)(j:Col):
  (part H j).natDegree≤B-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[part_coeff]
 by_contra hn
 have he:(tagVec i j).degree≤B:=(le_totalDegree (mem_support_iff.mpr hn)).trans_eq hb
 rw[tag_deg] at he
 omega

theorem part_top(ht:Raw.altitude 131071 H=131071*B+m)(j:Col):
  top (part H j) (131071*(B-g j)+m):=by
 intro i hi
 rw[part_coeff] at hi ⊢
 have h:=(Raw.altitude_iff.mp ht.le) _ (mem_support_iff.mpr hi)
 rw[tag_deg] at h
 omega

def base(j:Col):Shape:=vec j.1 j.2.1 j.2.2 0

def fac(k:Type)[Field k](j:Col):Polynomial k:=
 (-2:Polynomial k)^j.2.1*6^j.2.2

theorem at_part(x:Shape)(p:Polynomial k)(α β:k):
  tube α β (monomial x p) =
   Polynomial.aeval (cc (Polynomial.C β)+lead α) (Polynomial.monomial (x 0) p) *
   cc (fac k (col x))*monomial (base (col x)) 1:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,tube_C,map_prod]
 simp_rw [map_pow,tube_X]
 rw[Polynomial.aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp only[Fin.prod_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
  fac,col,map_mul,map_pow,map_neg,map_ofNat,map_one]
 change cc p*((cc (Polynomial.C β)+lead α)^x 0*(xx 0^x 1 *
   ((-2*xx 1)^x 2*((6*xx 2)^x 3*1)))) =
  cc p*(cc (Polynomial.C β)+lead α)^x 0*((-2)^x 2*6^x 3) *
   (1*(xx 0^x 1*(xx 1^x 2*(xx 2^x 3*(xx 3^0*1)))))
 simp only[mul_pow,pow_zero];ring

def shifted(H:Form k)(β:k)(j:Col):=
 Polynomial.taylor (Polynomial.C β) (part H j)

theorem tube_sum(hb:Box H)(α β:k):
  tube α β H= ∑j∈cols,
   Polynomial.aeval (lead α) (shifted H β j)*cc (fac k j)*monomial (base j) 1:=by
 conv=>lhs;rw[H.as_sum,map_sum,←sum_fiberwise_of_maps_to hb.tag]
 refine sum_congr rfl fun j hj=> ?_
 rw[shifted,Polynomial.taylor_apply,Polynomial.aeval_comp,map_add,Polynomial.aeval_X,
  Polynomial.aeval_C,algebraMap_eq,add_comm,part,map_sum,sum_mul,sum_mul]
 refine sum_congr rfl fun x hx=> ?_
 rw[at_part,(mem_filter.mp hx).2]
set_option maxHeartbeats 260000

def shear(α:k):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Fin 4=>lineX α^i.val*xx i

theorem shear_X(α:k)(i:Fin 4):shear α (xx i)=lineX α^i.val*xx i:=aeval_X _ _

theorem shear_mono(α:k)(x:Shape)(p:Polynomial k):
  shear α (monomial x p)=monomial x (localX α^(ord x)*p):=by
 have he: ∑i:Fin 4,i.val*x i=ord x:=by rw[ord_eq];simp[Fin.sum_univ_succ];ring
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (shear α),shear_X,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
 ring

theorem shear_coeff(α:k)(F:Form k)(x:Shape):
  (shear α F).coeff x=localX α^(ord x)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [shear_mono,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]

def wind(k:Type)[Field k]:Form k:=MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3
def face(k:Type)[Field k](j:Col)(i:ℕ):Form k:=
 monomial (base j) 1*wind k^i

theorem at_wind(α:k):lead α=lineX α*shear α (wind k):=by
 simp only[wind,lead,map_add,shear_X,Fin.val_zero,Fin.val_one,Fin.val_ofNat]
 change _=lineX α*(lineX α^0*xx 0+lineX α^1*xx 1+lineX α^2*xx 2+lineX α^3*xx 3)
 ring

theorem at_base(j:Col)(α:k):
  shear α (monomial (base j) 1)=lineX α^(r j)*monomial (base j) 1:=by
 have he:ord (base j)=r j:=by
  rw[ord_eq]
  change j.2.1+2*j.2.2+3*0=r j
  unfold r;omega
 rw[shear_mono,he,lineX,←map_pow,C_mul_monomial]

def input(H:Form k)(α β:k)(j:Col)(i:ℕ):Polynomial k:=
 (localX α)^(4+i-r j)*fac k j*(shifted H β j).coeff i

def tape(H:Form k)(α β:k)(j:Col):Form k:=
 ∑i∈range ((shifted H β j).natDegree+1),cc (input H α β j i)*face k j i

theorem rotate{a b c d e f g h:Form k}(he:a*d=g*h):
  a*b*c*(d*e*f)=g*(c*(h*f)*b*e):=by
 calc
  _=a*d*(b*c*e*f):=by ring
  _=_:=by rw[he];ring

theorem at_tape(hj:j∈cols)(H:Form k)(α β:k):
  shear α (tape H α β j)=lineX α^4 *
   (Polynomial.aeval (lead α) (shifted H β j)*cc (fac k j)*monomial (base j) 1):=by
 rw[tape,map_sum,Polynomial.aeval_eq_sum_range,sum_mul,sum_mul,mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[input,face,map_mul,algHom_C,algebraMap_eq,map_mul (shear α),at_base,map_pow (shear α),
  map_mul,map_mul,map_pow,Algebra.smul_def,algebraMap_eq,at_wind,mul_pow (lineX α) (shear α (wind k))]
 have hh:=(stats hj).1
 have he:lineX α^(4+i-r j)*lineX α^r j=lineX α^4*lineX α^i:=by
  rw[←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
 change lineX α^(4+i-r j)*cc (fac k j)*cc ((shifted H β j).coeff i) *
   (lineX α^r j*monomial (base j) 1*(shear α (wind k))^i)=_
 exact rotate he

theorem face_degree(k:Type)[Field k](j:Col)(i:ℕ):
  (face k j i).IsHomogeneous (g j+i):=by
 have h₀:(wind k).IsHomogeneous 1:=
  (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
 have h₁:(monomial (base j) 1:Form k).IsHomogeneous (g j):=by
  apply isHomogeneous_monomial
  rw[deg_eq]
  change j.1+j.2.1+j.2.2+0=g j
  rfl
 exact h₁.mul (by simpa using h₀.pow i)

def sig(H:Form k)(α β:k)(n:ℕ)(j:Col):=
 if g j≤n then input H α β j (n-g j) else 0

theorem at_coeff(H:Form k)(α β:k)(j:Col)(hn:x.degree=n):
  (tape H α β j).coeff x=sig H α β n j*(face k j (n-g j)).coeff x:=by
 rw[tape,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_C_mul]
 by_cases he:g j≤n
 · rw[sig,if_pos he,sum_eq_single (n-g j)]
   · intro i hi hne
     rw[(face_degree k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
   intro hi
   rw[mem_range] at hi
   rw[input,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:(shifted H β j).natDegree<n-g j),mul_zero,zero_mul]
 rw[sig,if_neg he,zero_mul]
 refine sum_eq_zero fun i hi=> ?_
 rw[(face_degree k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]

theorem read_row(hb:Box H)(hp:lineX α^m∣tube α β H)
  (hn:x.degree=n)(hw:q+ord x≤4+m):
  localX α^q∣ ∑j∈cols,sig H α β n j*(face k j (n-g j)).coeff x:=by
 have ht:shear α (∑j∈cols,tape H α β j)=lineX α^4*tube α β H:=by
  rw[tube_sum hb,map_sum,mul_sum]
  exact sum_congr rfl fun j hj=>at_tape hj H α β
 obtain⟨F,hF⟩:=hp
 rw[hF,←mul_assoc,←pow_add,lineX,←map_pow] at ht
 have he:=congrArg (fun G:Form k=>G.coeff x) ht
 simp only[shear_coeff,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,at_coeff H α β _ hn] at he
 have hh:=dvd_mul_of_dvd_left (pow_dvd_pow (localX α) hw) (F.coeff x)
 rw[←he,add_comm q,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh

def ways(j:Col):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,a,b,c,d=>if j=(a,b,c)∧d=0 then 1 else 0
 | i+1,a,b,c,d=>
  (if a=0 then 0 else ways j i (a-1) b c d) +
  (if b=0 then 0 else ways j i a (b-1) c d) +
  (if c=0 then 0 else ways j i a b (c-1) d) +
  (if d=0 then 0 else ways j i a b c (d-1))

theorem way(k:Type)[Field k](j:Col)(i a b c d:ℕ):
  (face k j i).coeff (vec a b c d)=(ways j i a b c d:Polynomial k):=by
 induction i generalizing a b c d with
 | zero=>
  have hh:base j=vec a b c d↔j=(a,b,c)∧d=0:=by
   constructor
   · intro he
     have h₀:j.1=a:=congrArg (fun x:Shape=>x 0) he
     have h₁:j.2.1=b:=congrArg (fun x:Shape=>x 1) he
     have h₂:j.2.2=c:=congrArg (fun x:Shape=>x 2) he
     have h₃:0=d:=congrArg (fun x:Shape=>x 3) he
     rw[←h₀,←h₁,←h₂,←h₃]
     exact⟨rfl,rfl⟩
   rintro ⟨rfl,rfl⟩
   rfl
  simp only[face,pow_zero,mul_one,MvPolynomial.coeff_monomial,hh,ways]
  split<;>simp
 | succ i ih=>
  have ha:vec a b c d-Finsupp.single 0 1=vec (a-1) b c d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hb:vec a b c d-Finsupp.single 1 1=vec a (b-1) c d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hc:vec a b c d-Finsupp.single 2 1=vec a b (c-1) d:=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hd:vec a b c d-Finsupp.single 3 1=vec a b c (d-1):=by
   ext u;fin_cases u<;>simp[vec,Finsupp.single_apply]
  have hh:face k j (i+1)=face k j i*(MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3):=by
   rw[face,face,pow_succ,←mul_assoc];rfl
  rw[hh,ways]
  simp only[mul_add,MvPolynomial.coeff_add,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,ha,hb,hc,hd,
   show vec a b c d 0=a from rfl,show vec a b c d 1=b from rfl,show vec a b c d 2=c from rfl,
   show vec a b c d 3=d from rfl,ih,ite_not,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero]

def num(n:ℕ)(x j:Col):=
 ways j (n-g j) (n-g x) x.1 x.2.1 x.2.2

abbrev Paper:=List (ℤ×Col)

def total(n:ℕ)(j:Col):Paper→ℤ
 | []=>0
 | (p,x)::L=>p*(num n x j:ℤ)+total n j L

def good(n m e:ℕ)(x:Col):=
 g x≤n∧n+e+g x+r x≤4+m
instance (n m e:ℕ) (x:Col):Decidable (good n m e x):=by unfold good;infer_instance

theorem one_line{x:Col}{e:ℕ}(hb:Box H)(hp:lineX α^m∣tube α β H)(hx:good n m e x):
  localX α^(n+e)∣ ∑j∈cols,(num n x j:Polynomial k)*sig H α β n j:=by
 have h₀:(tagVec (n-g x) x).degree=n:=by rw[tag_deg,Nat.sub_add_cancel hx.1]
 have h₁:n+e+ord (tagVec (n-g x) x)≤4+m:=by
  rw[ord_eq]
  change n+e+(x.1+2*x.2.1+3*x.2.2)≤4+m
  have hh:=hx.2
  unfold g r at hh
  omega
 have hh:=read_row hb hp h₀ h₁
 simp only[tagVec,way] at hh
 simp only[num,mul_comm _ (sig H α β n _)]
 exact hh

theorem many_lines{L:Paper}{e:ℕ}(hb:Box H)(hp:lineX α^m∣tube α β H)
  (hx:∀p∈L,good n m e p.2):
  localX α^(n+e)∣ ∑j∈cols,(total n j L:Polynomial k)*sig H α β n j:=by
 induction L with
 | nil=>simp[total]
 | cons p L ih=>
  rcases p with ⟨p,x⟩
  have h₀:good n m e x:=hx (p,x) (by simp)
  specialize ih (fun i hi=>hx i (List.mem_cons_of_mem _ hi))
  have h₁:=dvd_add (dvd_mul_of_dvd_right (one_line hb hp h₀) (p:Polynomial k)) ih
  simpa only[total,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
   sum_add_distrib,←mul_sum] using h₁

variable{e:ℕ}{A:Finset Col}{L:Paper}
def live(A:Finset Col)(n e:ℕ)(j:Col):=
 g j≤n∧n≤cap j∧j∉A∧4<g j+r j+e
instance (A:Finset Col) (n e:ℕ) (j:Col):Decidable (live A n e j):=
 by unfold live;infer_instance

def ticket(A:Finset Col)(j:Col)(n m e u:ℕ)(L:Paper):=
 j∈cols∧g j≤n∧g j+r j=4∧(u=1∨u=2) ∧
  (∀p∈L,good n m e p.2)∧(∀x∈cols,live A n e x →
   total n x L=if x=j then (u:ℤ) else 0)
instance (A:Finset Col) (j:Col) (n m e u:ℕ) (L:Paper):Decidable (ticket A j n m e u L):=
 by unfold ticket;infer_instance

theorem skipped(hb:Box H)(ha:∀x∈A,part H x=0)
  (hc:j∈cols)(hj:¬live A n e j)(α β:k):localX α^(n+e)∣sig H α β n j:=by
 unfold sig
 split
 case isFalse=>exact dvd_zero _
 case isTrue h=>
  unfold input
  by_cases h₁:j∈A
  · rw[shifted,ha _ h₁,map_zero,Polynomial.coeff_zero,mul_zero]
    exact dvd_zero _
  by_cases h₂:cap j<n
  · have he:(shifted H β j).natDegree<n-g j:=by
     have hh:g j≤cap j:=by have:=(stats hc).2;unfold cap;split<;>omega
     rw[shifted,Polynomial.natDegree_taylor];have:=part_size hb j;omega
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
    exact dvd_zero _
  have hl:g j+r j+e≤4:=le_of_not_gt fun h₃=>hj ⟨h,by omega,h₁,h₃⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

theorem isolate(hb:Box H)(ha:∀x∈A,part H x=0)
  (hp:lineX α^m∣tube α β H)(ht:ticket A j n m e u L):
  localX α^(n+e)∣(u:Polynomial k)*sig H α β n j:=by
 obtain⟨hj,_,_,_,hx,hy⟩:=ht
 have hh:=many_lines hb hp hx
 have he:localX α^(n+e)∣ ∑x∈cols,
   (((total n x L:Polynomial k)-(if x=j then (u:Polynomial k) else 0))*sig H α β n x):=by
  refine Finset.dvd_sum fun x hx'=> ?_
  by_cases h:live A n e x
  · rw[hy x hx' h]
    split<;>simp
  exact dvd_mul_of_dvd_right (skipped hb ha hx' h _ _) _
 simp only[sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',if_pos hj] at he
 simpa only[sub_sub_cancel] using dvd_sub hh he

variable[CharP k 2130706433]
theorem small_unit(k:Type)[Field k][CharP k 2130706433](u:ℕ)(hu:0<u)(hs:u<2130706433):
  IsUnit (u:Polynomial k):=by
 have he:(u:k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 u).not.mpr (Nat.not_dvd_of_pos_of_lt hu hs)
 simpa only[map_natCast] using (isUnit_iff_ne_zero.mpr he).map (Polynomial.C:k →+* Polynomial k)

theorem extract(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  (ht:ticket A j n m e u L):
  localX α^e∣(shifted H β j).coeff (n-g j):=by
 have hh:=isolate hb ha hp ht
 obtain⟨hj,hg,hr,hu,_⟩:=ht
 have hv:IsUnit ((u:Polynomial k)*fac k j):=by
  refine(small_unit k u (by omega) (by omega)).mul ?_
  have h₀:IsUnit (2:Polynomial k):=by simpa using small_unit k 2 Dp Dp
  have h₁:IsUnit (6:Polynomial k):=by simpa using small_unit k 6 Dp Dp
  exact(h₀.neg.pow _).mul (h₁.pow _)
 rw[sig,if_pos hg,input,show 4+(n-g j)-r j=n by omega,pow_add,
  show ∀a b c d:Polynomial k,a*(b*c*d)=a*c*(b*d) by intros;ring] at hh
 have hm:=(hv.dvd_mul_left).mp hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hm
set_option maxHeartbeats 10000000
def tier(a b i m t:ℕ):=m≤2*t+i+a∧m≤t+i+b

theorem ticket_out(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  {b:ℕ}(ht:ticket A j n b e u L)
  (hn:(shifted H β j).coeff (n-g j)≠0):
  b≤m→e≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)):=
 fun hh=>(Polynomial.le_rootMultiplicity_iff hn).mpr (extract hb ha ((pow_dvd_pow _ hh).trans hp) ht)

theorem ticket_tail(hb:Box H)(ha:∀x∈A,part H x=0)(hp:lineX α^m∣tube α β H)
  {b:ℕ}(ht:ticket A j n b e u L)(he:5≤e)
  (hn:(shifted H β j).coeff (n-g j)≠0):
  b≤m→e+(m-b)≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)):=by
 intro hm
 have ht':ticket A j n m (e+(m-b)) u L:=by
  obtain⟨hc,hh,hr,hu,hg,ht⟩:=ht
  refine⟨hc,hh,hr,hu,?_,?_⟩
  · intro p hp'
    specialize hg p hp'
    unfold good at hg ⊢
    omega
  intro x hx hl
  apply ht x hx
  unfold live at hl ⊢
  exact⟨hl.1,hl.2.1,hl.2.2.1,by omega⟩
 exact ticket_out hb ha hp ht' hn le_rfl

theorem n35Y(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 0≠0):
  tier 0 2 0 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_out (j:=(1,0,1)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0):=
  ticket_tail (j:=(1,0,1)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(1,(0,1,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35Z(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 1≠0):
  tier 0 2 1 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(2,0,0)),(2,(0,1,0)),(-1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(2,(0,1,0)),(-2,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_out (j:=(1,0,1)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1):=
  ticket_tail (j:=(1,0,1)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36a(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 2≠0):
  tier 0 2 2 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(3,(0,1,0)),(2,(2,0,0)),(-2,(0,0,1)),(-1,(3,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_out (j:=(1,0,1)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2):=
  ticket_tail (j:=(1,0,1)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36b(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 3≠0):
  tier 0 2 3 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,0,0)),(4,(0,1,0)),(-2,(0,0,1)),(3,(2,0,0)),(-1,(3,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_out (j:=(1,0,1)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3):=
  ticket_tail (j:=(1,0,1)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36c(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 4≠0):
  tier 0 2 4 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(4,(0,0,0)),(5,(0,1,0)),(-2,(0,0,1)),(4,(2,0,0)),(-1,(3,0,0)),(-6,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_out (j:=(1,0,1)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4):=
  ticket_tail (j:=(1,0,1)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36d(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 5≠0):
  tier 0 2 5 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(10,(0,0,0)),(6,(0,1,0)),(-2,(0,0,1)),(5,(2,0,0)),(-1,(3,0,0)),(-10,(1,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_out (j:=(1,0,1)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5):=
  ticket_tail (j:=(1,0,1)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36e(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 6≠0):
  tier 0 2 6 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(20,(0,0,0)),(7,(0,1,0)),(-2,(0,0,1)),(6,(2,0,0)),(-1,(3,0,0)),(-15,(1,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_out (j:=(1,0,1)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6):=
  ticket_tail (j:=(1,0,1)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36f(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 7≠0):
  tier 0 2 7 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(7,(1,0,0)),(8,(0,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(-35,(0,0,0)),(8,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_out (j:=(1,0,1)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(-28,(0,0,0)),(8,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7):=
  ticket_tail (j:=(1,0,1)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(8,(0,1,0)),(-8,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36g(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (1,0,1)).coeff 8≠0):
  tier 0 2 8 m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(8,(1,0,0)),(9,(0,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(-44,(0,0,0)),(9,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_out (j:=(1,0,1)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(-36,(0,0,0)),(9,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8):=
  ticket_tail (j:=(1,0,1)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(9,(0,1,0)),(-9,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem all101(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (1,0,1)).coeff i≠0):
  tier 0 2 i m (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff i)):=by
 have he:i≤8:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (1,0,1)).natDegree≤8 from part_size hb (1,0,1))
 interval_cases i
 · exact n35Y hb ha hp hn
 · exact n35Z hb ha hp hn
 · exact n36a hb ha hp hn
 · exact n36b hb ha hp hn
 · exact n36c hb ha hp hn
 · exact n36d hb ha hp hn
 · exact n36e hb ha hp hn
 · exact n36f hb ha hp hn
 · exact n36g hb ha hp hn

theorem n35P(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 0≠0):
  tier 0 2 0 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_out (j:=(0,2,0)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 0):=
  ticket_tail (j:=(0,2,0)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35Q(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 1≠0):
  tier 0 2 1 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_out (j:=(0,2,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 1):=
  ticket_tail (j:=(0,2,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35R(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 2≠0):
  tier 0 2 2 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_out (j:=(0,2,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 2):=
  ticket_tail (j:=(0,2,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35S(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 3≠0):
  tier 0 2 3 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-2,(1,0,0)),(2,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(3,(1,0,0)),(-2,(2,0,0)),(-2,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_out (j:=(0,2,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 3):=
  ticket_tail (j:=(0,2,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35T(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 4≠0):
  tier 0 2 4 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(5,(0,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-7,(0,0,0)),(6,(1,0,0)),(-1,(0,0,1)),(-3,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_out (j:=(0,2,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 4):=
  ticket_tail (j:=(0,2,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35U(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 5≠0):
  tier 0 2 5 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(9,(0,0,0)),(-4,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-16,(0,0,0)),(10,(1,0,0)),(-1,(0,0,1)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_out (j:=(0,2,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 5):=
  ticket_tail (j:=(0,2,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35V(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 6≠0):
  tier 0 2 6 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(14,(0,0,0)),(-5,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-30,(0,0,0)),(15,(1,0,0)),(-1,(0,0,1)),(-5,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_out (j:=(0,2,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 6):=
  ticket_tail (j:=(0,2,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35W(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 7≠0):
  tier 0 2 7 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-7,(1,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_out (j:=(0,2,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 7):=
  ticket_tail (j:=(0,2,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n35X(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (0,2,0)).coeff 8≠0):
  tier 0 2 8 m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-8,(1,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_out (j:=(0,2,0)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff 8):=
  ticket_tail (j:=(0,2,0)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem all020(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (0,2,0)).coeff i≠0):
  tier 0 2 i m (Polynomial.rootMultiplicity α ((shifted H β (0,2,0)).coeff i)):=by
 have he:i≤8:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (0,2,0)).natDegree≤8 from part_size hb (0,2,0))
 interval_cases i
 · exact n35P hb ha hp hn
 · exact n35Q hb ha hp hn
 · exact n35R hb ha hp hn
 · exact n35S hb ha hp hn
 · exact n35T hb ha hp hn
 · exact n35U hb ha hp hn
 · exact n35V hb ha hp hn
 · exact n35W hb ha hp hn
 · exact n35X hb ha hp hn

theorem n36h(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 0≠0):
  tier 1 3 0 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(1,(1,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_out (j:=(2,1,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(3,0,0)),(-2,(0,1,0)),(1,(1,0,0)),(1,(0,0,1)),(1,(1,1,0)),(-2,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0):=
  ticket_tail (j:=(2,1,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(1,(1,0,0)),(-1,(0,1,0)),(-2,(2,0,0)),(1,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36i(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 1≠0):
  tier 1 3 1 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(2,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-6,(0,1,0)),(3,(1,0,0)),(3,(0,0,1)),(2,(1,1,0)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_out (j:=(2,1,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1):=
  ticket_tail (j:=(2,1,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36j(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 2≠0):
  tier 1 3 2 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-1,(0,0,0)),(3,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-1,(0,0,0)),(6,(1,0,0)),(-8,(0,1,0)),(-5,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_out (j:=(2,1,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2):=
  ticket_tail (j:=(2,1,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36k(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 3≠0):
  tier 1 3 3 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-3,(0,0,0)),(4,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-4,(0,0,0)),(10,(1,0,0)),(-10,(0,1,0)),(-6,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_out (j:=(2,1,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3):=
  ticket_tail (j:=(2,1,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36l(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 4≠0):
  tier 1 3 4 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-6,(0,0,0)),(5,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-10,(0,0,0)),(15,(1,0,0)),(-12,(0,1,0)),(-7,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_out (j:=(2,1,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4):=
  ticket_tail (j:=(2,1,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36m(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (2,1,0)).coeff 5≠0):
  tier 1 3 5 m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-10,(0,0,0)),(6,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-20,(0,0,0)),(21,(1,0,0)),(-14,(0,1,0)),(-8,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_out (j:=(2,1,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5):=
  ticket_tail (j:=(2,1,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem all210(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (2,1,0)).coeff i≠0):
  tier 1 3 i m (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff i)):=by
 have he:i≤5:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (2,1,0)).natDegree≤5 from part_size hb (2,1,0))
 interval_cases i
 · exact n36h hb ha hp hn
 · exact n36i hb ha hp hn
 · exact n36j hb ha hp hn
 · exact n36k hb ha hp hn
 · exact n36l hb ha hp hn
 · exact n36m hb ha hp hn

theorem n36n(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 0≠0):
  tier 1 4 0 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=4) (e:=2) (u:=2) (L:=[(-2,(1,0,0)),(2,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=6) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(1,(0,0,0)),(-3,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_out (j:=(4,0,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(1,(0,0,0)),(-3,(1,0,0)),(3,(0,1,0)),(3,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0):=
  ticket_tail (j:=(4,0,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(1,(0,0,0)),(-1,(1,0,0)),(1,(2,0,0)),(-1,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36o(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 1≠0):
  tier 1 4 1 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=5) (e:=2) (u:=2) (L:=[(-3,(1,0,0)),(5,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=7) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(3,(0,0,0)),(-4,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_out (j:=(4,0,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(4,(0,0,0)),(-6,(1,0,0)),(4,(0,1,0)),(4,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1):=
  ticket_tail (j:=(4,0,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(5,(0,0,0)),(-4,(1,0,0)),(3,(2,0,0)),(-2,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36p(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 2≠0):
  tier 1 4 2 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=6) (e:=2) (u:=2) (L:=[(-4,(1,0,0)),(9,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(6,(0,0,0)),(-5,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_out (j:=(4,0,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(10,(0,0,0)),(-10,(1,0,0)),(5,(0,1,0)),(5,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2):=
  ticket_tail (j:=(4,0,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(15,(0,0,0)),(-10,(1,0,0)),(6,(2,0,0)),(-3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36q(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 3≠0):
  tier 1 4 3 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=7) (e:=2) (u:=2) (L:=[(-5,(1,0,0)),(14,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=9) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(10,(0,0,0)),(-6,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_out (j:=(4,0,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(20,(0,0,0)),(-15,(1,0,0)),(6,(0,1,0)),(6,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3):=
  ticket_tail (j:=(4,0,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(35,(0,0,0)),(-20,(1,0,0)),(10,(2,0,0)),(-4,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem n36r(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(hn:(shifted H β (4,0,0)).coeff 4≠0):
  tier 1 4 4 m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=8) (e:=2) (u:=2) (L:=[(-6,(1,0,0)),(20,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=10) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(15,(0,0,0)),(-7,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_out (j:=(4,0,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(35,(0,0,0)),(-21,(1,0,0)),(7,(0,1,0)),(7,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4):=
  ticket_tail (j:=(4,0,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(70,(0,0,0)),(-35,(1,0,0)),(15,(2,0,0)),(-5,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tier
 omega

theorem all400(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:lineX α^m∣tube α β H)(i:ℕ)(hn:(shifted H β (4,0,0)).coeff i≠0):
  tier 1 4 i m (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff i)):=by
 have he:i≤4:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[shifted,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (4,0,0)).natDegree≤4 from part_size hb (4,0,0))
 interval_cases i
 · exact n36n hb ha hp hn
 · exact n36o hb ha hp hn
 · exact n36p hb ha hp hn
 · exact n36q hb ha hp hn
 · exact n36r hb ha hp hn

open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Aster71.Family}{ρ:K →+* k}

theorem notes_of(ρ:K →+* k)(hd:Scalar7109.Contact.Fits fam 131071)
  (F:Biv k)(hf:F≠0)(hb:0<F.natDegree)(hu:F.natDegree≤8):
  Notes (Scalar7109.Contact.grid ρ) (Scalar7109.Contact.word ρ fam) F:=by
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
 have hex:∃z∈fam.labels,tr F ((fam.g z).map ρ)≠0:=by
  by_contra! hh
  have h:=(hh x hx).trans (hh y hy).symm
  unfold tr at h
  have ht:F.natDegree<2130706433:=by omega
  have h₀:=(small_unit k F.natDegree hb ht).ne_zero
  have h₁:=mul_ne_zero h₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
  exact hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective
   (mul_left_cancel₀ h₁ (add_left_cancel h))))
 obtain⟨z,hz,hn⟩:=hex
 refine⟨(fam.g z).map ρ,(Polynomial.natDegree_map_le ..).trans (hd z hz),hn,?_⟩
 obtain⟨s,hs,hh⟩:=Scalar7109.Contact.chosen ρ fam hz
 rw[←hs]
 calc
  _= ∑i∈s,(1:ℕ):=by simp
  _≤ ∑i∈s,if ((fam.g z).map ρ).eval (Scalar7109.Contact.grid ρ i) =
    Scalar7109.Contact.word ρ fam i then 1 else 0:=by
     exact sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
  _≤_:=sum_le_sum_of_subset (subset_univ _)

theorem land{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hp:P≠0)(hc:Fintype.card ι=262144)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    tier a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑i,μ i)≤(∑i,effort (pin i) (msg i) P)+262144*(81*a+79*b):=by
 have hl (t:ι):160*μ t≤effort (pin t) (msg t) P+(81*a+79*b):=by
  obtain⟨i,hi,he⟩:=attained hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=attained hp (pin t) (msg t) 1
  have h₁:=(ht t i hi).1
  have h₂:=(ht t j hj).2
  unfold effort
  omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 omega

theorem any_part(hu:Raw.index H=4)(hb:Box H):
  part H (1,0,1)≠0∨part H (0,2,0)≠0∨part H (2,1,0)≠0∨part H (4,0,0)≠0:=by
 have hn:H≠0:=by intro he;rw[he,Raw.index,weightedTotalDegree] at hu;simp at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
 have hw:ord x=4:=he.symm.trans hu
 have hv:part H (col x)≠0:=by
  intro hz
  have hh:=part_coeff (x 0) H (col x)
  rw[hz,Polynomial.coeff_zero,reconstruct] at hh
  exact mem_support_iff.mp hx hh.symm
 have hc:col x=(1,0,1)∨col x=(0,2,0)∨col x=(2,1,0)∨col x=(4,0,0):=by
  have h₀:=hb.tag x hx
  rw[ord_eq] at hw
  simp only[cols,col,mem_insert,mem_singleton,Prod.mk.injEq] at h₀ ⊢
  omega
 rcases hc with h|h|h|h
 · exact Or.inl (h ▸ hv)
 · exact Or.inr (Or.inl (h ▸ hv))
 · exact Or.inr (Or.inr (Or.inl (h ▸ hv)))
 · exact Or.inr (Or.inr (Or.inr (h ▸ hv)))

variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP E 2130706433]
include E in
theorem from_part{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤d)(hd:d≤8)(hw:top P (w+m))
  (hs:262144*(81*a+79*b)+2797489*d+241*w≤Four.need B)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    tier a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑i,μ i)≤Four.need B+241*m:=by
 have hl:=land hp hc ht
 have hx:=effort_bound E hi hc hp (hu.trans hd) hn
 have hw':=Discs.weight_le.mpr hw
 omega

include E in
theorem allowance(ρ:K →+* k)(hd:Scalar7109.Contact.Fits fam 131071)
  (hb:Box H)(hu:Raw.index H=4)(hB:H.totalDegree=B)(hr:B≤10)
  (ht:Raw.altitude 131071 H=131071*B+m)
  (μ:I→ℕ)(hp:∀i,Aster71.Contact.Precision (Scalar7109.Contact.grid ρ i)
    (Scalar7109.Contact.word ρ fam i) H (μ i)):
  160*(∑i,μ i)≤Four.need B+241*m:=by
 have hi:=Scalar7109.Contact.grid_inj ρ
 have hc:=IRSProfile.card_index
 have he:∀x∈(∅ : Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · exact from_part E (a:=0) (b:=2) (B:=B) (m:=m) (d:=B-2) (w:=131071*(B-2)) (μ:=μ)
    hi hc h0 (part_limit hB (1,0,1)) (by omega) (part_top ht (1,0,1))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all101 hb he (hp i).divides)
 by_cases h1:part H (0,2,0)≠0
 · exact from_part E (a:=0) (b:=2) (B:=B) (m:=m) (d:=B-2) (w:=131071*(B-2)) (μ:=μ)
    hi hc h1 (part_limit hB (0,2,0)) (by omega) (part_top ht (0,2,0))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all020 hb he (hp i).divides)
 by_cases h2:part H (2,1,0)≠0
 · have ha2:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
    simp only[mem_insert,mem_singleton]
    rintro x (rfl|rfl)
    · exact not_not.mp h0
    · exact not_not.mp h1
   exact from_part E (a:=1) (b:=3) (B:=B) (m:=m) (d:=min (B-3) 5) (w:=131071*(B-3)) (μ:=μ)
    hi hc h2 (le_min (part_limit hB (2,1,0)) (part_size hb (2,1,0))) (by omega) (part_top ht (2,1,0))
    (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all210 hb ha2 (hp i).divides)
 have h3:part H (4,0,0)≠0:=(((any_part hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 exact from_part E (a:=1) (b:=4) (B:=B) (m:=m) (d:=min (B-4) 4) (w:=131071*(B-4)) (μ:=μ)
  hi hc h3 (le_min (part_limit hB (4,0,0)) (part_size hb (4,0,0))) (by omega) (part_top ht (4,0,0))
  (by unfold Four.need;omega) (notes_of ρ hd) (fun i=>all400 hb ha3 (hp i).divides)

end Scalar7109.Prism
end
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71

noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
section

def OnLine(p q a b c:ℕ):=(p+q)*b=p*a+q*c
def BelowLine(p q a b c:ℕ):=(p+q)*b≤p*a+q*c

theorem weights(hl:a≤b)(hh:b≤c):∃p q,0<p+q∧OnLine p q a b c:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hl
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hh
 by_cases hz:0<t+s
 · exact⟨t,s,hz,by unfold OnLine;ring⟩
 exact⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below(h:OnLine p q a b c):BelowLine p q a b c:=h.le

theorem OnLine.fixed(p q u:ℕ):OnLine p q u u u:=Nat.add_mul _ _ _

theorem OnLine.add(h:OnLine p q a b c)(k:OnLine p q i j l):
  OnLine p q (a+i) (b+j) (c+l):=by
 unfold OnLine at *
 rw[Nat.mul_add,h,k]
 ring

theorem OnLine.scale(h:OnLine p q a b c)(v:ℕ):
  OnLine p q (v*a) (v*b) (v*c):=by
 unfold OnLine at *
 rw[mul_left_comm,h]
 ring

theorem OnLine.sub(h:OnLine p q a b c)(k:OnLine p q i j l)
  (ha:i≤a)(hb:j≤b)(hc:l≤c):
  OnLine p q (a-i) (b-j) (c-l):=by
 unfold OnLine at *
 have hp:=Nat.mul_le_mul_left p ha
 have hq:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega

theorem OnLine.cut(h:OnLine p q a b c)(k:OnLine p q i j l):
  BelowLine p q (a-i) (b-j) (c-l):=by
 unfold BelowLine
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega

theorem BelowLine.add(h:BelowLine p q a b c)(k:BelowLine p q i j l):
  BelowLine p q (a+i) (b+j) (c+l):=by
 unfold BelowLine at *
 rw[Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
 omega

theorem BelowLine.strict(h:BelowLine p q a b c)(k:OnLine p q i j l)
  (hp:0<p+q)(ha:a< i)(hc:c<l):b<j:=by
 have h₁:=Nat.mul_le_mul_left p ha
 have h₂:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_succ] at h₁ h₂
 refine Nat.lt_of_mul_lt_mul_left (show(p+q)*b<(p+q)*j from ?_)
 unfold OnLine at k
 unfold BelowLine at h
 omega

end


section

variable{L D P Q:ℕ}

theorem OnLine.right(h:OnLine p q a b c)(d:ℕ):
  OnLine p q (a*d) (b*d) (c*d):=by simpa only[mul_comm d] using h.scale d

theorem OnLine.columns(h:OnLine p q i j l)(a w d:ℕ):
  BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
   (Contact.columns a w w d l):=by
 simp only[Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>h.cut (OnLine.fixed p q (d*x.degree))

def allowed(d L m e:ℕ):=
 d≤178305∧e*(L+178305-d)+L≤m*178305

theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee(h:allowed d L m e):e*(L+178305-d)≤m*178305:=
 (Nat.le_add_right _ _).trans h.2

theorem allowed.limit(h:allowed d L m e):L≤Contact.limitAt d L m e:=by
 have:=h.2
 unfold Contact.limitAt
 omega

theorem OnLine.limits(h:OnLine p q i j l)(g:OnLine p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e):=by
 have he:=(h.add (OnLine.fixed p q 178305)).sub g (hi.1.trans (Nat.le_add_left _ _))
  (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
 exact(OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w<n*sizeBox a w

theorem relaxed.sound{δ:ℕ}(h:relaxed d L b u a w m e δ):
  Contact.Gain d L b u a w m e δ:=
 Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate{δ:ℕ}(h₁:relaxed d i b u a w m e δ)
  (h₂:relaxed d l b u a w m e δ)(h₃:allowed d l m e)(hi:i≤j)(hl:j≤l):
  Contact.Gain d j b u a w m e δ:=by
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hr:=(((OnLine.fixed p q (262144*δ)).below.add
  (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
 exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end


section

variable{δ L:ℕ}

def endTest(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧d*(w-u)≤n-L ∧
  262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w<n*massFast a w)

theorem end_sound(h:endTest d L b u a w m e δ=true):relaxed d L b u a w m e δ:=by
 simp only[endTest,decide_eq_true_eq] at h
 obtain⟨hd,ha,ht,hw,he⟩:=h
 unfold relaxed
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha]
 exact he

structure Step where
 total:ℕ
 width:ℕ
 depth:ℕ
 step:ℕ
 high:ℕ
 toll:ℕ

def Step.passes(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178305∧e*(j+178305-d)+j≤ m*178305∧Tests.Below b u (a+b) (w+u) n) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def usable(d b u n L:ℕ):=
 ∃a w m e δ,Contact.Meter b u a w m e δ∧Contact.Gain d L b u a w m e δ ∧
  Tests.Below b u (a+b) (w+u) n

theorem Step.sound{x:Step}(h:x.passes d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  usable d b u n L:=by
 simp only[passes,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def schedule(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178305< i)
 | i,x::xs=>x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound{xs:List Step}(h:schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178305):usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[schedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)

def gridTest(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (97+b) (39+u) n) && schedule d b u n (d*b) xs

theorem grid_sound{xs:List Step}(h:gridTest d b u n xs=true):
  Contact.GridCertificate d b u n:=by
 rw[gridTest,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl=>schedule_sound h.2 hi hl⟩

end
end Scalar7109.Biv
end
namespace Scalar7109.Biv
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41H{j:ℕ}(hi:1490001≤j)(hl:j≤2674575):
  usable 131071 11 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨9462,4438,9153,247,1545000,181219739220949⟩,
  ⟨9785,4739,9606,261,1606875,226990466327085⟩,
  ⟨9153,4681,9052,237,1699687,201936090568062⟩,
  ⟨7004,3981,7150,191,1838905,90605467919508⟩,
  ⟨5844,3632,6144,157,2047732,57567398022843⟩,
  ⟨6031,4040,6458,153,2360972,83317259787870⟩,
  ⟨6775,4930,7567,169,2674575,177348436857497⟩]) Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal5:Contact.GridCertificate 131071 5 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨8409,3049,7113,188,835354,59271223179540⟩,
  ⟨8825,3236,7524,193,920783,75328573331952⟩,
  ⟨11936,4260,10224,251,992863,245486333483958⟩,
  ⟨9514,3545,8267,208,1053680,109815490735390⟩,
  ⟨10903,4048,9473,228,1104993,191122510642772⟩,
  ⟨10071,3997,8901,223,1162719,161265677695233⟩,
  ⟨5070,1941,4488,109,1211424,9818125007498⟩,
  ⟨8632,3258,7615,176,1252518,81304269452845⟩,
  ⟨10379,4420,9372,233,1298748,218618594792340⟩,
  ⟨10681,4508,9708,239,1350756,245179984722695⟩,
  ⟨10288,4364,9440,232,1409265,217382553969771⟩,
  ⟨10336,4376,9471,222,1475087,224983993332981⟩,
  ⟨10607,4436,9806,227,1549136,249255265513427⟩,
  ⟨6257,2902,5869,137,1632440,38084728255748⟩,
  ⟨8825,4023,8380,193,1726157,150061220383128⟩,
  ⟨8789,5198,7781,128,1783050,256614180920771⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal6:Contact.GridCertificate 131071 6 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨7775,2890,6700,173,966425,47521428282200⟩,
  ⟨9786,3650,8504,214,1051854,123174294870610⟩,
  ⟨7269,2767,6349,155,1123934,39833402662211⟩,
  ⟨8935,3529,7917,197,1184751,99791525623004⟩,
  ⟨7659,2967,6815,166,1236064,52809699246116⟩,
  ⟨6001,2352,5347,126,1293790,20696610989085⟩,
  ⟨8186,3485,7453,184,1358731,86243740429141⟩,
  ⟨9337,3889,8545,207,1413524,142503996237746⟩,
  ⟨9101,3768,8311,192,1475165,129378970925827⟩,
  ⟨9302,3927,8604,200,1544510,150108580557798⟩,
  ⟨7679,3344,7131,161,1622522,75906529125961⟩,
  ⟨6981,3152,6599,151,1710285,57338162412901⟩,
  ⟨7798,3862,7496,172,1809018,111209988278895⟩,
  ⟨5577,2974,5522,129,1957117,35376730262628⟩,
  ⟨5709,3848,4744,48,1961355,63193034249184⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41J:Contact.GridCertificate 131071 12 4 7000000000000000:=
 grid_sound (xs:=[
  ⟨9039,4360,8927,228,1752851,171972013160676⟩,
  ⟨6760,3856,6885,173,1955351,82169366683118⟩,
  ⟨6665,4229,7061,170,2259101,107665803617832⟩,
  ⟨6097,4279,6723,148,2714726,106823496665850⟩,
  ⟨5635,4113,5288,70,2852880,89074873170927⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal7:Contact.GridCertificate 131071 7 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨7127,2702,6248,157,1097496,36430510922956⟩,
  ⟨5939,2310,5247,129,1182925,18893510950520⟩,
  ⟨6116,2396,5467,134,1255005,22097078631297⟩,
  ⟨6144,2456,5507,131,1315822,23828402497321⟩,
  ⟨7527,2956,6797,159,1384240,53007051292240⟩,
  ⟨7706,3159,7009,161,1461210,64865139917002⟩,
  ⟨6676,2847,6164,144,1526153,40404915211469⟩,
  ⟨7275,3164,6810,160,1599213,60716204073801⟩,
  ⟨7664,3363,7184,162,1681405,77950119829772⟩,
  ⟨7244,3359,6939,160,1773871,71713907971709⟩,
  ⟨7450,3425,7117,156,1851889,80637047918968⟩,
  ⟨6108,3229,6049,140,1968916,50348008241349⟩,
  ⟨6059,3700,6175,143,2139660,69016579317573⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal2:Contact.GridCertificate 131071 2 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨8583,2983,6927,200,502141,52732195344527⟩,
  ⟨8548,2939,6963,187,616047,52736302682816⟩,
  ⟨8954,3189,7407,203,688128,69575847357624⟩,
  ⟨10514,3765,8739,230,748945,136411597869410⟩,
  ⟨10959,3958,9191,242,800258,166723384624132⟩,
  ⟨12828,4585,10819,281,843552,312113210637505⟩,
  ⟨11780,4356,9970,255,880080,239261410654384⟩,
  ⟨12129,4507,10333,264,921174,275257326688865⟩,
  ⟨11910,4547,10251,266,967404,273598430814094⟩,
  ⟨11389,4332,9858,254,1006410,230482840615733⟩,
  ⟨10741,4221,9388,247,1039320,196350606736599⟩,
  ⟨12025,4686,10473,262,1076343,307139355381931⟩,
  ⟨12060,4970,10650,276,1117993,350836799704260⟩,
  ⟨9498,3941,8442,219,1153135,138516084467784⟩,
  ⟨9064,3394,7984,192,1192669,95472934918697⟩,
  ⟨8367,3381,6960,116,1248135,80869694917858⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal3:Contact.GridCertificate 131071 3 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨7386,2592,6075,169,633212,30911735958209⟩,
  ⟨7963,2813,6614,179,718641,43426598366340⟩,
  ⟨12756,4491,10652,275,790721,291098916790559⟩,
  ⟨11619,4112,9797,252,851538,206807400907347⟩,
  ⟨12347,4619,10497,270,902851,297348812565334⟩,
  ⟨11976,4631,10292,270,946145,284474757874918⟩,
  ⟨12162,4590,10496,269,994850,294101399461190⟩,
  ⟨8641,3352,7531,196,1035944,80120713999855⟩,
  ⟨10994,4085,9509,230,1070616,195653366814085⟩,
  ⟨8981,3614,7892,201,1109622,102789693931668⟩,
  ⟨8826,3681,7847,204,1153503,104292661743076⟩,
  ⟨5430,2122,4815,119,1202868,13390818040237⟩,
  ⟨6708,2539,5905,137,1234106,29636842134408⟩,
  ⟨10399,3955,9220,214,1280963,175275046854652⟩,
  ⟨11921,5023,10809,267,1333676,376666033124836⟩,
  ⟨11241,4863,10307,258,1378151,318710506284477⟩,
  ⟨6132,2682,5103,74,1426440,29021963270549⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal4:Contact.GridCertificate 131071 4 5 7000000000000000:=
 grid_sound (xs:=[
  ⟨8077,2919,6780,185,764283,48899288852166⟩,
  ⟨8473,3042,7153,186,849712,60013118235741⟩,
  ⟨6128,2181,5177,128,903772,16441438891392⟩,
  ⟨8627,3153,7378,185,964589,69315706857202⟩,
  ⟨9616,3638,8326,213,1015902,116353324017308⟩,
  ⟨10038,3841,8698,215,1059196,143204878885002⟩,
  ⟨9234,3641,8088,203,1107901,110398252355552⟩,
  ⟨11296,4476,9966,250,1148995,253367788014739⟩,
  ⟨6972,2646,6152,149,1195225,34331913439456⟩,
  ⟨6795,2579,5982,139,1234231,31358537320626⟩,
  ⟨11609,4398,10285,238,1278112,270097052386306⟩,
  ⟨10844,4831,9903,253,1327477,287377292321471⟩,
  ⟨10065,4294,9209,228,1383012,199531591483990⟩,
  ⟨10525,4596,9647,231,1445488,254761873490651⟩,
  ⟨9059,3852,8355,196,1515773,135551242594213⟩,
  ⟨8134,3593,7623,182,1582502,97247114242427⟩,
  ⟨8852,5053,7208,75,1604745,229708301828462⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41I:Contact.GridCertificate 131071 11 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨7859,4459,7974,252,1517717,115336545656627⟩,
  ⟨11966,7271,12526,396,1631622,760725631567604⟩,
  ⟨7093,4573,7540,224,1802479,114576162316463⟩,
  ⟨22973,15703,25206,704,2058764,15818492846099511⟩,
  ⟨7571,5665,8574,215,2443191,259677992170257⟩,
  ⟨16597,12346,14232,142,2496270,5934681051786446⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41K:Contact.GridCertificate 131071 12 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨7835,4885,8296,243,1812851,159506201942944⟩,
  ⟨6836,4746,7631,209,2172851,134666804547024⟩,
  ⟨7941,6070,9324,228,2674575,358205715005699⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41M:Contact.GridCertificate 131071 13 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨7002,4469,7583,218,1943922,113365976672098⟩,
  ⟨22880,15835,25433,653,2303922,17530923397184569⟩,
  ⟨15123,11570,17739,408,2843922,4962048945503533⟩,
  ⟨5851,4379,4942,39,2852880,104002534943498⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41N:Contact.GridCertificate 131071 14 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨6060,3894,6551,176,2074993,67685743526137⟩,
  ⟨7230,5038,8005,193,2434993,185284411144267⟩,
  ⟨18801,14329,21895,476,2974993,12183508671728993⟩,
  ⟨11781,8816,10238,91,3031185,1800313276408432⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41O:Contact.GridCertificate 131071 15 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨11690,7659,12626,319,2206064,1024457400795512⟩,
  ⟨17719,12451,19961,473,2566064,7138864892951590⟩,
  ⟨7986,6050,9237,190,3106064,405457143845723⟩,
  ⟨20326,15210,18912,217,3209490,16786101506687293⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41P:Contact.GridCertificate 131071 16 3 7000000000000000:=
 grid_sound (xs:=[
  ⟨11461,7569,12358,294,2337135,1007235108449586⟩,
  ⟨17087,11999,19167,429,2697135,6409181842412409⟩,
  ⟨8568,6529,10044,203,3237135,566790763695710⟩,
  ⟨17790,13396,20097,364,3387795,10532849946168725⟩]) Kq

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n41L:Contact.GridCertificate 131071 13 4 7000000000000000:=
 grid_sound (xs:=[
  ⟨6890,3726,7121,184,1943922,80034844416757⟩,
  ⟨6163,3891,6552,156,2303922,79150094052177⟩,
  ⟨5898,4149,6604,143,2843922,97998386895989⟩,
  ⟨4326,3187,4776,92,3031185,33358685621998⟩]) Kq
end Scalar7109.Biv
noncomputable section
namespace Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable{a b d e i j l m n p q u w y L δ r x:ℕ}
theorem OnLine.volume_hi(h:OnLine p q i j l)(a w r d:ℕ):
  BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.volume_eq(h:OnLine p q i j l)(r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

def entryFee(d L b u a w y r m e δ:ℕ):=
 volumeTest b u a w y r d (Contact.limitAt d L m e) L δ

def interval(b u d r n i l a w y m e δ:ℕ):=
 decide ((d≤178305∧e*(l+178305-d)+l≤m*178305)∧d*a≤Contact.limitAt d l m e∧Tests.Below b u (a+b) (w+u) n) &&
 meter b u a w y r m e δ &&
 entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

def canCut(b u d r n j:ℕ):= ∃a w y m e δ,meter b u a w y r m e δ=true ∧
  advantage b u a w y r d (Contact.limitAt d j m e) j δ∧Tests.Below b u (a+b) (w+u) n

theorem interval_sound(h:interval b u d r n i l a w y m e δ=true)
  (hi:i≤j)(hl:j≤l):canCut b u d r n j:=by
 simp only[interval,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed d l m e at h₃
 refine⟨_,_,_,_,_,_,hm,?_,hb⟩
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):d*a≤Contact.limitAt d k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hr:=(OnLine.fixed p q (262144*δ)).below.add
  (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
 exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (volume_sound h₁) (volume_sound h₂)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n4Ua(hr:11≤r)(hr':r≤15)(hi:1441781≤j)(hl:j≤1490000):
  canCut 11 4 131071 r 7000000000000000 j:=by
 interval_cases r
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7387) (w:=3514) (y:=1174)
    (m:=7103) (e:=194) (δ:=67925265214533) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7813) (w:=3717) (y:=1331)
    (m:=7511) (e:=205) (δ:=85031195803806) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7246) (w:=3385) (y:=1217)
    (m:=6948) (e:=188) (δ:=60605784821695) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7621) (w:=3558) (y:=1533)
    (m:=7301) (e:=197) (δ:=74054101281751) Kq hi hl
 · exact interval_sound (i:=1441781) (l:=1490000) (a:=7863) (w:=3670) (y:=1833)
    (m:=7524) (e:=202) (δ:=83954732673243) Kq hi hl

variable{zCap P G U f:ℕ}
theorem OnLine.pairHi(h:OnLine p q i j l)(a w zCap P r d:ℕ):
  BelowLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.pairEq(h:OnLine p q i j l)(zCap P r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)


variable{B:ℕ}
variable{rare:Bool}

def pairTest(B:ℕ)(rare:Bool)(G r i l a w zCap P y m e δ f U:ℕ):=
 decide ((131071≤178305∧e*(l+178305-131071)+l≤m*178305) ∧
  131071*a≤Contact.limitAt 131071 l m e∧131071*B≤ i∧Tests.Below B 4 (a+B) (w+4) 7000000000000000) &&
 Four.ticket B rare a w zCap P y G r m e U f l δ &&
 Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 i m e) i (Four.tariff B rare f i δ) &&
 Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 l m e) l (Four.tariff B rare f l δ)

def canPair(B:ℕ)(rare:Bool)(G r j:ℕ):= ∃a w zCap P y m e U f δ,
  Four.ticket B rare a w zCap P y G r m e U f j δ=true ∧
  Four.advantage B a w zCap P y G r (Contact.limitAt 131071 j m e) j (Four.tariff B rare f j δ) ∧
  Tests.Below B 4 (a+B) (w+4) 7000000000000000

theorem pair_sound(h:pairTest B rare G r i l a w zCap P y m e δ f U=true)
  (hi:i≤j)(hl:j≤l):canPair B rare G r j:=by
 simp only[pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,h₀,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed 131071 l m e at h₃
 refine⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
 · exact hm
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q 131071) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):131071*a≤Contact.limitAt 131071 k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hs:=hg.sub (OnLine.fixed p q (131071*B)) h₀ (h₀.trans hi) (h₀.trans (hi.trans hl))
 have hr:=((OnLine.fixed p q δ).add (hs.scale (Four.rate B rare*f))).below.add
  (he.pairHi (a-B) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
 exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (Four.volume_sound h₁) (Four.volume_sound h₂)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y7(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 5 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
   (y:=4227) (m:=19800) (e:=126) (δ:=1614354840061747693312) (f:=2973729086794) (U:=8714667049482066)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y8(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 5 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
   (y:=4245) (m:=20046) (e:=102) (δ:=1653100024824807393280) (f:=3002740938800) (U:=8887408490584595)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y9(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 6 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
   (y:=4227) (m:=19800) (e:=126) (δ:=1615954778728782546048) (f:=2970415947403) (U:=8717922162067058)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3za(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 6 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
   (y:=4245) (m:=20046) (e:=102) (δ:=1654596675126761136512) (f:=3000019418905) (U:=8890778180167483)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zb(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 7 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
   (y:=4227) (m:=19800) (e:=126) (δ:=1617560742381085710080) (f:=2967100455210) (U:=8721198235540190)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zc(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 7 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
   (y:=4245) (m:=20046) (e:=102) (δ:=1656093757034592763776) (f:=2997295974541) (U:=8894147861809631)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zd(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 8 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
   (y:=4227) (m:=19800) (e:=126) (δ:=1619248886332490327168) (f:=2963782609099) (U:=8724785778409525)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3ze(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 8 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
   (y:=4245) (m:=20046) (e:=102) (δ:=1657592106280976136960) (f:=2994570604802) (U:=8897520722799334)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zf(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 9 1 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
   (y:=4227) (m:=19800) (e:=126) (δ:=1620938434996653140864) (f:=2960462407957) (U:=8728376655309910)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zg(hi:655355≤j)(hl:j≤1460000):
  canPair 5 true 9 2 j:=by
 exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
   (y:=4245) (m:=20046) (e:=102) (δ:=1659090887540230509696) (f:=2991843308779) (U:=8900893575840572)
   Kq hi hl

theorem n2rC(hs:5≤G∧G≤9)(hr:r=1∨r=2)
  (hi:655355≤j)(hl:j≤1460000):canPair 5 true G r j:=by
 have hg:G=5∨G=6∨G=7∨G=8∨G=9:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3y7 hi hl
 · exact n3y8 hi hl
 · exact n3y9 hi hl
 · exact n3za hi hl
 · exact n3zb hi hl
 · exact n3zc hi hl
 · exact n3zd hi hl
 · exact n3ze hi hl
 · exact n3zf hi hl
 · exact n3zg hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder5(hi:1460001≤j)(hl:j≤1604745):
  usable 131071 5 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨11963,7082,11957,362,1525000,738701357588946⟩,
  ⟨5631,3443,5570,157,1604745,39805554351951⟩]) Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zj(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 6 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
   (y:=3443) (m:=16127) (e:=103) (δ:=756881491835780939776) (f:=1297971565824) (U:=4040505966050872)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zk(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 6 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
   (y:=3464) (m:=16359) (e:=83) (δ:=780401293438890508096) (f:=1324433218445) (U:=4153737750710199)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zl(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 7 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
   (y:=3443) (m:=16127) (e:=103) (δ:=757573772851776259648) (f:=1296505753705) (U:=4041844452017252)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zm(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 7 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
   (y:=3464) (m:=16359) (e:=83) (δ:=781023554039770557184) (f:=1323227487852) (U:=4155040209315025)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zn(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 8 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
   (y:=3443) (m:=16127) (e:=103) (δ:=758266768914969513344) (f:=1295038663446) (U:=4043184530060123)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zo(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 8 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
   (y:=3464) (m:=16359) (e:=83) (δ:=781646467391683825280) (f:=1322020712282) (U:=4156344229517869)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zp(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 9 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
   (y:=3443) (m:=16127) (e:=103) (δ:=758960034770657353856) (f:=1293570294306) (U:=4044524501009216)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zq(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 9 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
   (y:=3464) (m:=16359) (e:=83) (δ:=782269579996266015296) (f:=1320812891129) (U:=4157648080821337)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zh(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 10 1 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
   (y:=3443) (m:=16127) (e:=103) (δ:=759654016375231902080) (f:=1292100645542) (U:=4045866065393014)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zi(hi:786426≤j)(hl:j≤1460000):
  canPair 6 true 10 2 j:=by
 exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
   (y:=3464) (m:=16359) (e:=83) (δ:=782908944347450421184) (f:=1319604023791) (U:=4159012998095273)
   Kq hi hl

theorem n2rD(hs:6≤G∧G≤10)(hr:r=1∨r=2)
  (hi:786426≤j)(hl:j≤1460000):canPair 6 true G r j:=by
 have hg:G=6∨G=7∨G=8∨G=9∨G=10:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3zj hi hl
 · exact n3zk hi hl
 · exact n3zl hi hl
 · exact n3zm hi hl
 · exact n3zn hi hl
 · exact n3zo hi hl
 · exact n3zp hi hl
 · exact n3zq hi hl
 · exact n3zh hi hl
 · exact n3zi hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder6(hi:1460001≤j)(hl:j≤1783050):
  usable 131071 6 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨14000,7323,13705,394,1508750,1069553319376803⟩,
  ⟨13365,7768,13458,401,1581875,1136612513929119⟩,
  ⟨6403,4011,6497,186,1664140,72631136188910⟩,
  ⟨16315,10559,17049,492,1783050,3429686943206639⟩]) Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zv(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 7 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
   (y:=2904) (m:=13603) (e:=87) (δ:=406407882257092541184) (f:=651920845377) (U:=2148341360856720)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zw(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 7 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
   (y:=2926) (m:=13818) (e:=70) (δ:=421111921467616811008) (f:=670343413128) (U:=2221332160660783)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zx(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 8 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
   (y:=2904) (m:=13603) (e:=87) (δ:=406732960918226702848) (f:=651176797334) (U:=2148898909332970)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zy(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 8 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
   (y:=2926) (m:=13818) (e:=70) (δ:=421423862584660888832) (f:=669729347415) (U:=2221958828434283)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zz(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 9 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
   (y:=2904) (m:=13603) (e:=87) (δ:=407058442533366591488) (f:=650431979984) (U:=2149457289258080)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zA(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 9 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
   (y:=2926) (m:=13818) (e:=70) (δ:=421736192175807941376) (f:=669114651569) (U:=2222586400086927)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zr(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 10 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
   (y:=2904) (m:=13603) (e:=87) (δ:=407384059699225718528) (f:=649686392797) (U:=2150015480083286)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zs(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 10 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
   (y:=2926) (m:=13818) (e:=70) (δ:=422048636697573672704) (f:=668499325157) (U:=2223213831735935)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zt(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 11 1 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
   (y:=2904) (m:=13603) (e:=87) (δ:=407710080282301753600) (f:=648940035243) (U:=2150574503152006)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zu(hi:917497≤j)(hl:j≤1460000):
  canPair 7 true 11 2 j:=by
 exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
   (y:=2926) (m:=13818) (e:=70) (δ:=422361470131405547264) (f:=667883367749) (U:=2223842168143139)
   Kq hi hl

theorem n2rE(hs:7≤G∧G≤11)(hr:r=1∨r=2)
  (hi:917497≤j)(hl:j≤1460000):canPair 7 true G r j:=by
 have hg:G=7∨G=8∨G=9∨G=10∨G=11:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3zv hi hl
 · exact n3zw hi hl
 · exact n3zx hi hl
 · exact n3zy hi hl
 · exact n3zz hi hl
 · exact n3zA hi hl
 · exact n3zr hi hl
 · exact n3zs hi hl
 · exact n3zt hi hl
 · exact n3zu hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder7(hi:1460001≤j)(hl:j≤1961355):
  usable 131071 7 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨13650,7028,13319,379,1508750,936403331646959⟩,
  ⟨12129,6809,12092,354,1563593,713787881118266⟩,
  ⟨9633,5586,9578,266,1645857,312431361973051⟩,
  ⟨12806,8044,13183,374,1769253,1208917275432135⟩,
  ⟨11732,7766,12310,333,1954347,1013257888792988⟩,
  ⟨11469,8206,9428,88,1961355,1090738079110657⟩]) Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zH(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 8 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15585) (w:=7068) (zCap:=1895) (P:=3283)
   (y:=2186) (m:=11459) (e:=0) (δ:=262253224905781754752) (f:=495646106978) (U:=1469370602568164)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zI(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 8 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=14645) (w:=6656) (zCap:=1927) (P:=2662)
   (y:=2012) (m:=10768) (e:=0) (δ:=205760111043298248064) (f:=382045188858) (U:=1146383338554697)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zJ(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 9 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15702) (w:=7111) (zCap:=1946) (P:=3306)
   (y:=2138) (m:=11545) (e:=0) (δ:=270121191679821519616) (f:=509915113396) (U:=1512885087648681)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zK(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 9 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15653) (w:=7108) (zCap:=2163) (P:=2843)
   (y:=2106) (m:=11509) (e:=0) (δ:=268830991783360530048) (f:=498470486614) (U:=1497135069442670)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zB(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 10 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15853) (w:=7172) (zCap:=2054) (P:=3333)
   (y:=2086) (m:=11656) (e:=0) (δ:=281143551799825849472) (f:=530208527166) (U:=1574132601708095)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zC(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 10 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15785) (w:=7135) (zCap:=1923) (P:=2854)
   (y:=1977) (m:=11606) (e:=0) (δ:=273509433202516255040) (f:=505948197107) (U:=1522056918451449)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zD(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 11 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15819) (w:=7136) (zCap:=2012) (P:=3331)
   (y:=1944) (m:=11631) (e:=0) (δ:=277140677852470992192) (f:=521516151683) (U:=1550638586780209)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zE(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 11 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15887) (w:=7181) (zCap:=1906) (P:=2872)
   (y:=2007) (m:=11681) (e:=0) (δ:=280312735242646621952) (f:=518249136996) (U:=1559647950174800)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zF(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 12 1 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15770) (w:=7106) (zCap:=2039) (P:=3309)
   (y:=1859) (m:=11595) (e:=0) (δ:=273440265215424120448) (f:=514181643094) (U:=1529583111505230)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zG(hi:1048568≤j)(hl:j≤1500000):
  canPair 8 true 12 2 j:=by
 exact pair_sound (i:=1048568) (l:=1500000) (a:=15736) (w:=7115) (zCap:=1923) (P:=2846)
   (y:=1981) (m:=11570) (e:=0) (δ:=270524056334068590912) (f:=500210754259) (U:=1505240146693841)
   Kq hi hl

theorem n2rF(hs:8≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1048568≤j)(hl:j≤1500000):canPair 8 true G r j:=by
 have hg:G=8∨G=9∨G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3zH hi hl
 · exact n3zI hi hl
 · exact n3zJ hi hl
 · exact n3zK hi hl
 · exact n3zB hi hl
 · exact n3zC hi hl
 · exact n3zD hi hl
 · exact n3zE hi hl
 · exact n3zF hi hl
 · exact n3zG hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder8(hi:1500001≤j)(hl:j≤2139660):
  usable 131071 8 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨11963,6269,11774,335,1548750,582828207892646⟩,
  ⟨12189,6733,11992,327,1621875,719180789247605⟩,
  ⟨9544,5537,9629,265,1731562,311668808890337⟩,
  ⟨6279,3981,6446,171,1896092,74289949452606⟩,
  ⟨5135,3488,5429,138,2139660,41615753356840⟩]) Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zL(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 12 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12657) (w:=6077) (zCap:=1942) (P:=2812)
   (y:=1900) (m:=12146) (e:=336) (δ:=152470032587323867136) (f:=5836247493039) (U:=587463263893658)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zM(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 12 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12654) (w:=5866) (zCap:=1864) (P:=2367)
   (y:=2036) (m:=12034) (e:=323) (δ:=140927429740188925952) (f:=4874401471004) (U:=542469882352462)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zN(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 13 1 j:=by
 by_cases h0:j≤1319819
 · exact pair_sound (i:=1179639) (l:=1319819) (a:=13190) (w:=6035) (zCap:=1758) (P:=2834)
    (y:=2798) (m:=12391) (e:=339) (δ:=156688488370156863488) (f:=7326112844418) (U:=605045260984970)
    Kq (by omega) (by omega)
 by_cases h1:j≤1389910
 · exact pair_sound (i:=1319820) (l:=1389910) (a:=9980) (w:=4758) (zCap:=1436) (P:=2230)
    (y:=1757) (m:=9561) (e:=263) (δ:=57920085066967941120) (f:=2854442668894) (U:=223802032798624)
    Kq (by omega) (by omega)
 by_cases h2:j≤1424955
 · exact pair_sound (i:=1389911) (l:=1424955) (a:=9980) (w:=4758) (zCap:=1436) (P:=2230)
    (y:=1757) (m:=9561) (e:=263) (δ:=57920085066967941120) (f:=2854442668894) (U:=223802032798624)
    Kq (by omega) (by omega)
 by_cases h3:j≤1442478
 · exact pair_sound (i:=1424956) (l:=1442478) (a:=12613) (w:=5820) (zCap:=1567) (P:=2699)
    (y:=2529) (m:=11997) (e:=326) (δ:=136484994789418467328) (f:=4420033310993) (U:=525068969733030)
    Kq (by omega) (by omega)
 exact pair_sound (i:=1442479) (l:=1460000) (a:=13215) (w:=6315) (zCap:=1967) (P:=2933)
   (y:=2318) (m:=12666) (e:=349) (δ:=181217380008261582848) (f:=0) (U:=691289444001242)
   Kq (by omega) (by omega)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zO(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 false 13 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=11415) (w:=5291) (zCap:=1565) (P:=2165)
   (y:=1781) (m:=10861) (e:=292) (δ:=93317432103520436224) (f:=3154729017912) (U:=359132482098358)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zV(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 9 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=13826) (w:=6292) (zCap:=1764) (P:=2923)
   (y:=2039) (m:=10165) (e:=0) (δ:=174011553470572821371) (f:=310755497365) (U:=970096822248004)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zW(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 9 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=12350) (w:=5632) (zCap:=1478) (P:=2253)
   (y:=1850) (m:=9080) (e:=0) (δ:=110029897266627056183) (f:=193130383897) (U:=610089256857928)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zP(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 10 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=13943) (w:=6345) (zCap:=1865) (P:=2947)
   (y:=2041) (m:=10251) (e:=0) (δ:=180569793112275947969) (f:=322227298415) (U:=1006421674798146)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zQ(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 10 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=13913) (w:=6341) (zCap:=1765) (P:=2536)
   (y:=2041) (m:=10229) (e:=0) (δ:=178038012230064187809) (f:=312451170959) (U:=987127880157448)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zR(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 11 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=13792) (w:=6271) (zCap:=1771) (P:=2918)
   (y:=2003) (m:=10140) (e:=0) (δ:=172281014342305935274) (f:=307214707766) (U:=960005368427534)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zS(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 11 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=13558) (w:=6175) (zCap:=1672) (P:=2470)
   (y:=1980) (m:=9968) (e:=0) (δ:=160038057496843302537) (f:=280611655975) (U:=887080959002348)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zT(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 12 1 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=13943) (w:=6318) (zCap:=1694) (P:=2944)
   (y:=1937) (m:=10251) (e:=0) (δ:=178075066755510916360) (f:=316813839480) (U:=991569285920455)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3zU(hi:1179639≤j)(hl:j≤1460000):
  canPair 9 true 12 2 j:=by
 exact pair_sound (i:=1179639) (l:=1460000) (a:=11142) (w:=5071) (zCap:=1377) (P:=2028)
   (y:=1605) (m:=8192) (e:=0) (δ:=72947486858445234558) (f:=127771830818) (U:=404210583161356)
   Kq hi hl

theorem n2rH(hs:9≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1179639≤j)(hl:j≤1460000):canPair 9 true G r j:=by
 have hg:G=9∨G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3zV hi hl
 · exact n3zW hi hl
 · exact n3zP hi hl
 · exact n3zQ hi hl
 · exact n3zR hi hl
 · exact n3zS hi hl
 · exact n3zT hi hl
 · exact n3zU hi hl

theorem n2rG(hs:12≤G∧G≤13)(hr:r=1∨r=2)
  (hi:1179639≤j)(hl:j≤1460000):canPair 9 false G r j:=by
 have hg:G=12∨G=13:=by omega
 rcases hg with rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3zL hi hl
 · exact n3zM hi hl
 · exact n3zN hi hl
 · exact n3zO hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder9(hi:1460001≤j)(hl:j≤2317965):
  usable 131071 9 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨12597,5959,12096,331,1487000,566350264493681⟩,
  ⟨12055,5873,11700,323,1527500,512654255085069⟩,
  ⟨11710,5928,11544,322,1588250,505978221034029⟩,
  ⟨11207,6404,11163,305,1679375,564301737538201⟩,
  ⟨10234,5976,10480,286,1816062,432164866844119⟩,
  ⟨6117,3893,6412,168,2021092,70719772868551⟩,
  ⟨4700,3272,5130,129,2317965,32817201373742⟩]) Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3yV(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 false 12 1 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=11865) (w:=5639) (zCap:=1782) (P:=2612)
   (y:=1979) (m:=11325) (e:=312) (δ:=114987624747602413842) (f:=1929820832905) (U:=440572783814933)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3yW(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 false 12 2 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=11524) (w:=5320) (zCap:=1661) (P:=2152)
   (y:=1701) (m:=10916) (e:=293) (δ:=95885518405423260224) (f:=1488226316576) (U:=367262439836514)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3yX(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 false 13 1 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=10369) (w:=4877) (zCap:=1447) (P:=2311)
   (y:=1999) (m:=9875) (e:=270) (δ:=65666723004702258118) (f:=1084154051043) (U:=251582814468196)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3yY(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 false 13 2 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=11914) (w:=5579) (zCap:=1703) (P:=2753)
   (y:=2093) (m:=11336) (e:=309) (δ:=113838626552078203470) (f:=1858120351015) (U:=436118003605400)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3yZ(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 false 14 1 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12147) (w:=5677) (zCap:=1779) (P:=2658)
   (y:=2653) (m:=11549) (e:=314) (δ:=122182383840674670276) (f:=1926196736866) (U:=468014987585717)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y0(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 false 14 2 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=7516) (w:=3465) (zCap:=1020) (P:=1420)
   (y:=1007) (m:=7119) (e:=191) (δ:=17308068115893511870) (f:=269662712671) (U:=66294700770258)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y1(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 true 10 1 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12377) (w:=5657) (zCap:=1573) (P:=2629)
   (y:=1939) (m:=9099) (e:=0) (δ:=119046151120549353160) (f:=201541613276) (U:=660735123243749)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y2(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 true 10 2 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12216) (w:=5586) (zCap:=1569) (P:=2234)
   (y:=1902) (m:=8989) (e:=1) (δ:=112488880690260177916) (f:=186670723042) (U:=620476249846992)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y3(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 true 11 1 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12396) (w:=5673) (zCap:=1655) (P:=2638)
   (y:=1960) (m:=9113) (e:=0) (δ:=120535657438157327116) (f:=204028974298) (U:=668967053508471)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y4(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 true 11 2 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12367) (w:=5661) (zCap:=1502) (P:=2264)
   (y:=1965) (m:=9100) (e:=1) (δ:=117874378865968899610) (f:=195562740931) (U:=650135934410319)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y5(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 true 12 1 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12377) (w:=5667) (zCap:=1555) (P:=2636)
   (y:=1997) (m:=9099) (e:=0) (δ:=119466245829030441576) (f:=202163099148) (U:=662974772730711)
   Kq hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n3y6(hi:1310710≤j)(hl:j≤1440000):
  canPair 10 true 12 2 j:=by
 exact pair_sound (i:=1310710) (l:=1440000) (a:=12386) (w:=5666) (zCap:=1560) (P:=2266)
   (y:=1939) (m:=9114) (e:=1) (δ:=118905695561053286290) (f:=197178169287) (U:=655726149451618)
   Kq hi hl

theorem n2rB(hs:10≤G∧G≤12)(hr:r=1∨r=2)
  (hi:1310710≤j)(hl:j≤1440000):canPair 10 true G r j:=by
 have hg:G=10∨G=11∨G=12:=by omega
 rcases hg with rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3y1 hi hl
 · exact n3y2 hi hl
 · exact n3y3 hi hl
 · exact n3y4 hi hl
 · exact n3y5 hi hl
 · exact n3y6 hi hl

theorem n2rA(hs:12≤G∧G≤14)(hr:r=1∨r=2)
  (hi:1310710≤j)(hl:j≤1440000):canPair 10 false G r j:=by
 have hg:G=12∨G=13∨G=14:=by omega
 rcases hg with rfl|rfl|rfl<;>rcases hr with rfl|rfl
 · exact n3yV hi hl
 · exact n3yW hi hl
 · exact n3yX hi hl
 · exact n3yY hi hl
 · exact n3yZ hi hl
 · exact n3y0 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem n4fx(hi:1440001≤j)(hl:j≤2496270):
  usable 131071 10 4 7000000000000000 j:=
 schedule_sound (xs:=[
  ⟨11516,5330,10944,297,1442026,372569550473150⟩,
  ⟨11337,5232,10775,292,1445065,348188215921404⟩,
  ⟨10686,4955,10169,276,1449623,277987606434866⟩,
  ⟨10667,4992,10173,277,1456460,282009263922367⟩,
  ⟨10770,5008,10281,279,1466715,290255117098120⟩,
  ⟨11056,5212,10607,289,1482097,334078659888040⟩,
  ⟨10633,5098,10264,281,1505170,298685778319175⟩,
  ⟨10892,5300,10598,291,1539779,343715412496689⟩,
  ⟨9893,4873,9715,267,1591692,244030262889374⟩,
  ⟨7902,4070,7764,205,1669561,111829194884266⟩,
  ⟨8453,4831,8600,232,1786364,191742707193710⟩,
  ⟨6344,3896,6538,169,1961568,74479313201456⟩,
  ⟨7233,4752,7695,190,2224374,158409144177009⟩,
  ⟨8201,5925,8931,203,2496270,353740008633392⟩]) Kq hi hl

def pairBound(B:ℕ):ℕ:=if B=5 then 1460000 else if B=6 then 1460000 else if B=7 then 1460000 else if B=8 then 1500000 else if B=9 then 1460000 else 1440000

theorem weightedCases(hb:5≤B∧B≤10)(hs:B≤G∧G≤B+4)(ht:G≤12)
  (hr:r=1∨r=2)(hi:131071*B≤j)(hl:j≤pairBound B):
  canPair B true G r j:=by
 obtain⟨hb₀,hb₁⟩:=hb
 interval_cases B
 · exact n2rC (by omega) hr hi hl
 · exact n2rD (by omega) hr hi hl
 · exact n2rE (by omega) hr hi hl
 · exact n2rF (by omega) hr hi hl
 · exact n2rH (by omega) hr hi hl
 · exact n2rB (by omega) hr hi hl

end Scalar7109.Biv
end
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Aster71.Bevel Aster71.Bevel.Flat
theorem slope_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam d)(hm:meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
  (hg:advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
    (limitAt d (altitude d H) m e) (altitude d H) δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have ht:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 obtain⟨F,hF,hn,he⟩:=Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
 change F∈physical k a w w d (limitAt d (altitude d H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh

theorem n4Ub(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=11)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=11) (u:=4) (a:=97+11) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1490000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   have hx:Biv.canCut H.totalDegree (Raw.index H) 131071 (topSlope H) 7000000000000000
     (altitude 131071 H):=by
    rw[hb,hu]
    exact Biv.n4Ua (by omega) (by omega) (by omega) hsmall
   obtain⟨a,w,y,m,e,δ,hm,hg,hc⟩:=hx
   exact hc.sound.not_ge (slope_cost h g hd hm hg).le
 have hx:=Biv.n41H (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le

set_option maxHeartbeats 3500000 in
theorem pair_reject{B:ℕ}(h:Rich fam jets R H 7000000000000000)(g:Source ρ fam R E)
  (hd:Fits fam 131071)(hb:H.totalDegree=B)(hu:Raw.index H=4)
  (hB:5≤B∧B≤10)(hs:B≤topSlope H∧topSlope H≤B+4)
  (hi:131071*B≤altitude 131071 H)
  (hl:altitude 131071 H≤Biv.pairBound B):False:=by
 have hd':pderiv 3 H≠0:=by
  intro hzero
  apply h.full.derivative
  rw[pderiv_map,hzero,map_zero]
 have ht:Aster71.Clipped.endWeight H=1:=by
  have he:=Four.cap_four hu
  have hh:Aster71.Clipped.endWeight H≠0:=by
   rw[Aster71.Clipped.endWeight_eq]
   exact fun hh=>hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
  omega
 choose μ hμ using fun i=>precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
 have ha:Aster71.Raw.Atom R H:=⟨h.prime,h.divides,h.positive⟩
 have hprec:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 have ready:∃rare:Bool,
   Biv.canPair B rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ∧
   Four.credit B rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ≤
    ∑i,Four.coupon B rare (μ i):=by
  have hr:=Four.topPair_cases hu ht
  by_cases hh:13≤topSlope H
  · have hcases:B=9∨B=10:=by omega
    rcases hcases with rfl | rfl
    · exact⟨false,Biv.n2rG (by omega) hr hi hl,
       Four.nine_peak (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
    exact⟨false,Biv.n2rA (by omega) hr hi hl,
     Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
  by_cases bad:∃x∈H.support,x.degree=9∧3≤x 1+x 2+x 3
  · obtain⟨x,hx,hdeg,hg⟩:=bad
    have hx':Finsupp.weight Aster71.Bevel.slope x≤topSlope H:=
     Finset.le_sup (f:=Finsupp.weight Aster71.Bevel.slope) hx
    rw[Aster71.Bevel.slope_eq,hdeg] at hx'
    have he:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=by
     rw[Aster71.Bevel.slope_eq,hdeg]
     omega
    have hw:x 0≤6:=by rw[Aster71.Contact.deg_eq] at hdeg;omega
    have htotal:x.degree≤H.totalDegree:=le_totalDegree hx
    have hcases:B=9∨B=10:=by omega
    rcases hcases with rfl | rfl
    · exact⟨false,Biv.n2rG (by omega) hr hi hl,
       Four.nine_credit (grid_inj ρ) IRSProfile.card_index hprec hx he hdeg (by omega) _ _⟩
    exact⟨false,Biv.n2rA (by omega) hr hi hl,
     Four.crest_credit (grid_inj ρ) IRSProfile.card_index hprec hx he (.inl ⟨hdeg,hw⟩) _ _⟩
  have hbox:=Scalar7109.Prism.mk_box (hb.le.trans hB.2) hu (by omega) (by
   intro x hx hdeg
   by_contra! h3
   exact bad ⟨x,hx,hdeg,by omega⟩)
  refine⟨true,Biv.weightedCases hB hs (by omega) hr hi hl,?_⟩
  exact Four.level_credit (B:=B) (j:=altitude 131071 H) IRSProfile.card_index
   (Scalar7109.Prism.allowance E ρ hd hbox hu hb hB.2
    (m:=altitude 131071 H-131071*B) (by omega) μ hprec) _ _
 obtain⟨rare,ready,hcredit⟩:=ready
 obtain⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩:=ready
 refine hc.sound.not_ge (le_of_lt ?_)
 change (7000000000000000:ℚ)<Layers.slice B 4 (a+B) (w+4)
 rw[←hu,←hb]
 obtain⟨F,hF,hn,he⟩:=Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hcredit hm hg
 change F∈physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh

theorem slope5_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=5)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=5) (u:=4) (a:=97+5) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder5 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope6_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=6)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=6) (u:=4) (a:=97+6) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder6 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope7_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=7)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=7) (u:=4) (a:=97+7) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder7 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope8_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=8)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=8) (u:=4) (a:=97+8) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1500000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder8 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope9_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=9)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=9) (u:=4) (a:=97+9) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1460000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.remainder9 (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope_reject(g:Source ρ fam R E)(h:Rich fam jets R H 7000000000000000)
  (hb:H.totalDegree=10)(hu:Raw.index H=4)(hd:Fits fam 131071):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude 131071 H
 · have h₁:=(tall_cost h g he (le_refl 131071) hd).le
   rw[hb,hu] at h₁
   exact(Tests.Below.sound (b:=10) (u:=4) (a:=97+10) (w:=39+4)
    (n:=7000000000000000) Kq).not_ge h₁
 have hl:=altitude_degree 131071 h.prime.ne_zero
 by_cases hsmall:altitude 131071 H≤1440000
 · have hs:=slope_range H
   change H.totalDegree≤topSlope H∧topSlope H≤H.totalDegree+Raw.index H at hs
   exact pair_reject h g hd hb hu Dp (by omega) (by omega) hsmall
 have hx:=Biv.n4fx (j:=altitude 131071 H) (by omega) (by omega)
 have hx:Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
   (altitude 131071 H):=by rw[hb,hu];exact hx
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=hx
 exact hc.sound.not_ge (grid_cost h g hd hm hg).le


end Scalar7109.Contact
end
noncomputable section
namespace Scalar7109
open Koala73.Protocol
open Scalar7109.Layers Scalar7109.Contact
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem scalar_false(fam:Family)(hcount:10000000000000000=fam.labels.card)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131071):False:=by
 let k:=AlgebraicClosure K
 let ρ:=algebraMap K k
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom ρ.injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 obtain⟨F,hF,ha⟩:=Contact.new_seed (E:=E) ρ fam hcount hdeg
 obtain⟨g⟩:=Contact.realized (E:=E) Biv.sources ρ fam hdeg
 refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · intro H h hb hu
   exact Contact.slope_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.n4Ub (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal5

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal6

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41J

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal7

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal2

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal3

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.terminal4

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41I

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41K

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41M

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41N

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41O

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41P

 · intro H h hb hu
   refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz=>hdeg hz)
   rw[hb,hu]
   exact Biv.n41L

 · intro H h hb hu
   exact Contact.slope6_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope7_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope8_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope9_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)
 · intro H h hb hu
   exact Contact.slope5_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz=>hdeg hz)

end Scalar7109
end
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator
noncomputable section
private theorem small_deg{f:Polynomial K}(hf:f.degree<(P1.k:WithBot ℕ)):
  f.natDegree≤131071:=by
 by_cases hz:f=0
 · simp[hz]
 have a:f.natDegree<131072:=(natDegree_lt_iff_degree_lt hz).mpr hf
 omega
theorem separating_point(s:Finset (Polynomial K))
  (hs:s.card≤countBudget+1)
  (hd:∀f∈s,f.degree<(P1.k:WithBot ℕ)):
  ∃z:K,(∀i:I,P1.node i≠z)∧Set.InjOn (fun f=>eval z f) (s:Set (Polynomial K)):=by
 classical
 let bad (p:Polynomial K×Polynomial K):=(p.1-p.2).roots.toFinset
 let collision:=(s ×ˢ s).biUnion bad
 let nodes:Finset K:=Finset.univ.image P1.node
 have hcol:collision.card≤ s.card*s.card*131071:=by
  rw[←Finset.card_product]
  refine Finset.card_biUnion_le_card_mul _ _ _ ?_
  intro p hp
  obtain⟨hu,hv⟩:=Finset.mem_product.mp hp
  exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans
   ((natDegree_sub_le _ _).trans (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
 have hnodes:nodes.card≤262144:=
  Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
 have hsmall:(collision ∪ nodes).card<(Finset.univ:Finset K).card:=by
  rw[Finset.card_univ,Sol1.C64.native_field_card]
  exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
   (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
   Kq
 obtain⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card hsmall
 refine⟨z,fun i hi=>hz (Finset.mem_union.mpr (Or.inr
  (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))), ?_⟩
 intro f hf g hg hfg
 by_contra hne
 apply hz
 refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
  ⟨(f,g),Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
 change z∈(f-g).roots.toFinset
 rw[Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr hne),IsRoot.def,eval_sub]
 exact sub_eq_zero.mpr hfg
end
end Koala7101.Protocol
noncomputable section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Slices.Orbit
open scoped Classical
abbrev mereScalarCap:ℕ:=9999999999999999
theorem scalar_list:CJ0.ScalarList A mereScalarCap:=by
 intro w
 have hfin:(CJ0.close A w).Finite:=
  (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
   (show CJ0.k≤A by decide)).1
 refine⟨hfin, ?_⟩
 by_contra! h
 obtain⟨s,ss,hs⟩:=Finset.exists_subset_card_eq
  (show mereScalarCap+1≤hfin.toFinset.card by
   rw[←Set.ncard_eq_toFinset_card _ hfin];exact h)
 have hs':∀f∈s,f∈CJ0.close A w:=fun f hf=>hfin.mem_toFinset.mp (ss hf)
 obtain⟨z,_,hi⟩:=separating_point s (by rw[hs];decide) (fun f hf=>(hs' _ hf).1)
 let t:=s.image (eval z)
 have ht:t.card=mereScalarCap+1:=(Finset.card_image_of_injOn hi).trans hs
 have hu:∀x∈t, ∃f∈s,eval z f=x:=fun _ hx=>Finset.mem_image.mp hx
 choose! g hg he using hu
 have hn:Set.InjOn g (t:Set K):=by
  intro x hx y hy heq
  rw[←he x hx,←he y hy,heq]
 have hd:∀x∈t,(g x).natDegree≤131071:=by
  intro x hx
  by_cases hz:g x=0
  · simp[hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1:
   (g x).natDegree<131072)
 have hm:∀x∈t,178305≤(marks w (g x)).card:=
  fun x hx=>(hs' _ (hg x hx)).2
 let fam:Aster71.Family:=⟨w,g,t,by rw[ht];decide,hm,
  fun {x} hx=>(hd x hx).trans Dp,hn⟩
 exact Scalar7109.scalar_false fam ht.symm (fun {x} hx=>hd x hx)
end Koala7101.Protocol
end
