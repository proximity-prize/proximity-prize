import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
namespace Aster71.Hinge.Four
open Finset Contact
variable{a w p n m k P R v r j b t x z e δ:ℕ}
theorem tail_shift(hv:m+P+R≤a+v)(hp:2≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-2) R+triangle (R+1)*(v*(j+2-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by clear * - hp hb hj; omega)
theorem wide_shift(hp:2≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-2) (m-j) +
   tower w p*(peak a w p m*(j+2-b)):=by
 rw[correction,correction,tower,show(w-4)/2-(p-2)=w/2-p by clear * - hp hw; omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-4-2*(p-2+1+i)=w-2*(p+1+i) by clear * - hp; omega,
  show p-2+1+i=p+1+i-2 by omega]
 exact tail_shift (by unfold peak;clear * - hi; omega) (by omega) hb hj
theorem narrow_shift(hp:1≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-1) (m-j) +
   tower w p*(peak a w p m*(j+2-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=wide_shift (p:=p+1) (by omega) hw hb hj
 rw[show p+1-2=p-1 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by clear * - hw; omega,sum_range_succ']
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
 exact Trim.change_bound (by clear * - hk; omega) (by omega)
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
 clear * - hg x y u v; omega
end Aster71.Hinge.Four
noncomputable section
namespace Aster71.Bevel.Four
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
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by clear * -; omega) (by omega) ?_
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
 max (262144*158+2799089*(B-2)+241*(131071*(B-2)))
  (max (262144*318+2799089*min (B-3) 5+241*(131071*(B-3)))
   (262144*397+2799089*min (B-4) 4+241*(131071*(B-4))))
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
     a-B+(w-4)-(Flat.localTrim B 4 a w Y₀ (m-e*j)+l-(B+4)) by clear * - hb hw hy; omega]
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
  a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by clear * - hb hw hl hy hc'; omega]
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
 clear * - hs hh; omega
theorem nine_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (hd:x.degree=9)(hw:x 0<7)(l r:ℕ):
  credit 9 false l r (altitude 131071 H)≤ ∑i,coupon 9 false (μ i):=by
 change 262144-1*(altitude 131071 H-1179639)≤ ∑i,(7-μ i)
 have:=crest_bound hi hc hp hx ht hw 131071
 clear * - hd this; omega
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
 exact nine_credit hi hc hp hx ht (by clear * - hb hu ha hw hz hd; omega) (by omega) l r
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
   clear * - hd hh hr hz; omega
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
 clear * - hb hu ha hw hz; omega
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
    rate B rare*(altitude 131071 H-131071*B):=by unfold credit;clear * -; omega
  have hfee:=Nat.mul_le_mul_right f hbase
  rw[Nat.add_mul,show rate B rare*(altitude 131071 H-131071*B)*f =
   rate B rare*f*(altitude 131071 H-131071*B) by ring] at hfee
  unfold tariff
  clear * - hm hlocal hsum hfee; omega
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
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m:ℕ}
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
theorem res_high (hp : top P z) (hb : 0<b) (hu : b≤8) (hz : 131071*b ≤ z) :
    (res P b).natDegree ≤ fee b z := by
  let r (i : Fin (b+(b-1))) := 131071*i.val
  let c (j : Fin (b+(b-1))) : ℕ := j.addCases
    (fun x : Fin b => z-131071+131071*x.val) (fun x : Fin (b-1) => z+131071*x.val)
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
        have he := hp _ (left_ne_zero_of_mul hn)
        refine (Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
        rw [←Nat.cast_succ,natDegree_natCast,add_zero]
        have := hj.1
        clear * - hb hu he this; omega
      exact fun hn => (hn rfl).elim
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        intro hn
        have he := hp _ hn
        have := hj.1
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
end Scalar7109.Discs
end
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}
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
  178295≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)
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
  (hm:178295≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)):
  (∑i,toll (pin i) (msg i) G f)+131071*G.natDegree≤weight G+214920:=by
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
end Scalar7109.Discs
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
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
end Scalar7109.Discs
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem cost_1(hg:Irreducible G)(hd:G.natDegree=1)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤0+160*toll α β G f+0*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 clear * - hd hc hs hp; omega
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
end Scalar7109.Discs
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem constant_effort(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0):
  (∑i,effort (pin i) (msg i) P)≤2799089*P.natDegree+241*weight P:=by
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
  (∑i,effort (pin i) (msg i) G)≤2799089*G.natDegree+241*weight G:=by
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
   clear * - h₁ h₃ he; omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_2 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   clear * - h₁ h₃ he h₂; omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_3 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   clear * - h₁ h₃ he h₂; omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_4 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_5 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   clear * - h₁ h₃ he h₂; omega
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
  (∑i,effort (pin i) (msg i) P)≤2799089*P.natDegree+241*weight P:=by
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
  clear * - h₁ h₂ h₃ h₄; omega
end Scalar7109.Discs
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
abbrev Tri:=ℕ×ℕ×ℕ
def wt(x:Tri):=x.1+2*x.2.1+3*x.2.2
def size(x:Tri):=x.1+x.2.1+x.2.2
def expo(x:Tri)(i j r:ℕ):Tri:=
 (i+(x.2.1-j),j+(x.2.2-r),r)
def signBin(n i:ℕ):ℤ:=(-1)^i*n.choose i
def moment(x:Tri)(f:Tri→ℤ):ℤ:=
 ∑i∈range (x.1+1), ∑j∈range (x.2.1+1), ∑r∈range (x.2.2+1),
  signBin x.1 i*signBin x.2.1 j*signBin x.2.2 r*f (expo x i j r)
def restrict(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+8*x.2.1+32*x.2.2) else 0
def tripleList:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,3,0),(2,0,0),(2,0,1),(2,1,0),(2,1,1),(2,2,0),(3,0,0),(3,0,1),(3,1,0),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(5,0,0),(5,1,0),(6,0,0),(7,0,0)]
theorem in_list{x:Tri}(hx:wt x≤7):x∈tripleList:=by
 rcases x with ⟨a,b,c⟩
 change a+2*b+3*c≤7 at hx
 have ha:a≤7:=by omega
 have hb:b≤3:=by omega
 have hc:c≤2:=by omega
 interval_cases a<;>interval_cases b<;>interval_cases c<;>first | decide | omega
def table:ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,(0,0,2),t=>if t=0 then 3 else if t=1 then 3 else if t=8 then 3 else if t=2 then 1 else if t=9 then 1 else if t=16 then 1 else 0
 | 6,0,(0,3,0),t=>if t=0 then 2 else if t=1 then 2 else if t=2 then 2 else if t=3 then 1 else 0
 | 6,0,(1,1,1),t=>if t=0 then 12 else if t=1 then 7 else if t=8 then 3 else if t=2 then 2 else if t=9 then 1 else 0
 | 6,0,(2,2,0),t=>if t=0 then 9 else if t=1 then 4 else if t=2 then 1 else 0
 | 6,0,(3,0,1),t=>if t=0 then 6 else if t=1 then 1 else if t=8 then 1 else 0
 | 6,0,(4,1,0),t=>if t=0 then 6 else if t=1 then 1 else 0
 | 6,0,(6,0,0),t=>if t=0 then 1 else 0
 | 6,1,(0,0,2),t=>if t=0 then -15 else if t=1 then -5 else if t=8 then -5 else if t=2 then -1 else if t=32 then -5 else if t=9 then -1 else if t=16 then -1 else if t=33 then -1 else if t=40 then -1 else 0
 | 6,1,(0,3,0),t=>if t=0 then -10 else if t=1 then -5 else if t=8 then -3 else if t=2 then -1 else if t=32 then -3 else if t=9 then -1 else if t=3 then 1 else if t=33 then -1 else if t=4 then 1 else 0
 | 6,1,(1,1,1),t=>if t=0 then -60 else if t=1 then -25 else if t=8 then -21 else if t=2 then -9 else if t=32 then -18 else if t=9 then -6 else if t=3 then -3 else if t=16 then -4 else if t=33 then -4 else if t=10 then -1 else if t=4 then -1 else if t=40 then -2 else 0
 | 6,1,(2,2,0),t=>if t=0 then -45 else if t=1 then -20 else if t=8 then -12 else if t=2 then -6 else if t=32 then -12 else if t=9 then -3 else if t=33 then -3 else if t=4 then 1 else 0
 | 6,1,(3,0,1),t=>if t=0 then -30 else if t=1 then -10 else if t=8 then -10 else if t=2 then -2 else if t=32 then -8 else if t=9 then -2 else if t=16 then -2 else if t=33 then -1 else if t=40 then -1 else 0
 | 6,1,(4,1,0),t=>if t=0 then -30 else if t=1 then -10 else if t=8 then -7 else if t=2 then -2 else if t=32 then -7 else if t=9 then -1 else if t=33 then -1 else 0
 | 6,1,(6,0,0),t=>if t=0 then -5 else if t=1 then -1 else if t=8 then -1 else if t=32 then -1 else 0
 | 6,6,(0,0,2),t=>if t=64 then 1 else 0
 | 6,6,(0,3,0),t=>if t=24 then -1 else 0
 | 6,6,(1,1,1),t=>if t=41 then -1 else 0
 | 6,6,(2,2,0),t=>if t=18 then 1 else 0
 | 6,6,(3,0,1),t=>if t=35 then 1 else 0
 | 6,6,(4,1,0),t=>if t=12 then -1 else 0
 | 6,6,(6,0,0),t=>if t=6 then 1 else 0
 | 7,0,(0,2,1),t=>if t=0 then 7 else if t=1 then 7 else if t=8 then 2 else if t=2 then 7 else if t=9 then 2 else if t=3 then 3 else if t=10 then 1 else 0
 | 7,0,(1,0,2),t=>if t=0 then 7 else if t=1 then 4 else if t=8 then 4 else if t=2 then 1 else if t=9 then 1 else if t=16 then 1 else 0
 | 7,0,(1,3,0),t=>if t=0 then 7 else if t=1 then 5 else if t=2 then 3 else if t=3 then 1 else 0
 | 7,0,(2,1,1),t=>if t=0 then 21 else if t=1 then 9 else if t=8 then 4 else if t=2 then 2 else if t=9 then 1 else 0
 | 7,0,(3,2,0),t=>if t=0 then 14 else if t=1 then 5 else if t=2 then 1 else 0
 | 7,0,(4,0,1),t=>if t=0 then 7 else if t=1 then 1 else if t=8 then 1 else 0
 | 7,0,(5,1,0),t=>if t=0 then 7 else if t=1 then 1 else 0
 | 7,0,(7,0,0),t=>if t=0 then 1 else 0
 | 7,1,(0,2,1),t=>if t=0 then -42 else if t=1 then -12 else if t=8 then -12 else if t=2 then 3 else if t=32 then -10 else if t=9 then -1 else if t=3 then 6 else if t=16 then -2 else if t=33 then -1 else if t=10 then 2 else if t=4 then 3 else if t=40 then -1 else if t=34 then 1 else if t=11 then 1 else 0
 | 7,1,(1,0,2),t=>if t=0 then -42 else if t=1 then -27 else if t=8 then -17 else if t=2 then -17 else if t=32 then -13 else if t=9 then -9 else if t=3 then -9 else if t=16 then -4 else if t=33 then -6 else if t=10 then -4 else if t=4 then -3 else if t=40 then -2 else if t=17 then -1 else if t=34 then -2 else if t=11 then -1 else 0
 | 7,1,(1,3,0),t=>if t=0 then -42 else if t=1 then -32 else if t=8 then -12 else if t=2 then -17 else if t=32 then -12 else if t=9 then -7 else if t=3 then -6 else if t=33 then -7 else if t=10 then -2 else if t=4 then -1 else if t=34 then -2 else 0
 | 7,1,(2,1,1),t=>if t=0 then -126 else if t=1 then -36 else if t=8 then -36 else if t=2 then -1 else if t=32 then -28 else if t=9 then -5 else if t=3 then 6 else if t=16 then -6 else if t=33 then -2 else if t=10 then 2 else if t=4 then 3 else if t=40 then -3 else if t=34 then 2 else if t=11 then 1 else 0
 | 7,1,(3,2,0),t=>if t=0 then -84 else if t=1 then -39 else if t=8 then -19 else if t=2 then -14 else if t=32 then -19 else if t=9 then -6 else if t=3 then -3 else if t=33 then -6 else if t=10 then -1 else if t=34 then -1 else 0
 | 7,1,(4,0,1),t=>if t=0 then -42 else if t=1 then -12 else if t=8 then -12 else if t=2 then -2 else if t=32 then -9 else if t=9 then -2 else if t=16 then -2 else if t=33 then -1 else if t=40 then -1 else 0
 | 7,1,(5,1,0),t=>if t=0 then -42 else if t=1 then -12 else if t=8 then -8 else if t=2 then -2 else if t=32 then -8 else if t=9 then -1 else if t=33 then -1 else 0
 | 7,1,(7,0,0),t=>if t=0 then -6 else if t=1 then -1 else if t=8 then -1 else if t=32 then -1 else 0
 | 7,2,(0,2,1),t=>if t=0 then 14 else if t=8 then 5 else if t=2 then -5 else if t=32 then 5 else if t=9 then -1 else if t=3 then -5 else if t=16 then 2 else if t=33 then -1 else if t=10 then -2 else if t=4 then -3 else if t=40 then 2 else if t=34 then -2 else if t=11 then -1 else if t=5 then -1 else if t=64 then 2 else if t=24 then 1 else if t=35 then -1 else 0
 | 7,2,(1,0,2),t=>if t=0 then 21 else if t=1 then 15 else if t=8 then 10 else if t=2 then 10 else if t=32 then 10 else if t=9 then 6 else if t=3 then 6 else if t=16 then 3 else if t=33 then 6 else if t=10 then 3 else if t=4 then 3 else if t=40 then 3 else if t=17 then 1 else if t=34 then 3 else if t=11 then 1 else if t=5 then 1 else if t=64 then 3 else if t=41 then 1 else if t=35 then 1 else 0
 | 7,2,(1,3,0),t=>if t=0 then 42 else if t=1 then 10 else if t=8 then 15 else if t=2 then -5 else if t=32 then 15 else if t=9 then 1 else if t=3 then -9 else if t=16 then 4 else if t=33 then 1 else if t=10 then -3 else if t=4 then -7 else if t=40 then 4 else if t=34 then -3 else if t=11 then -2 else if t=5 then -3 else if t=64 then 4 else if t=35 then -2 else 0
 | 7,2,(2,1,1),t=>if t=0 then 112 else if t=1 then 60 else if t=8 then 50 else if t=2 then 30 else if t=32 then 46 else if t=9 then 22 else if t=3 then 14 else if t=16 then 16 else if t=33 then 19 else if t=10 then 8 else if t=4 then 6 else if t=40 then 13 else if t=17 then 4 else if t=34 then 6 else if t=11 then 2 else if t=5 then 2 else if t=64 then 10 else if t=24 then 2 else if t=41 then 2 else if t=35 then 1 else 0
 | 7,2,(3,2,0),t=>if t=0 then 126 else if t=1 then 45 else if t=8 then 45 else if t=2 then 5 else if t=32 then 45 else if t=9 then 9 else if t=3 then -9 else if t=16 then 10 else if t=33 then 9 else if t=10 then -3 else if t=4 then -9 else if t=40 then 10 else if t=34 then -3 else if t=11 then -3 else if t=5 then -4 else if t=64 then 10 else if t=35 then -3 else 0
 | 7,2,(4,0,1),t=>if t=0 then 56 else if t=1 then 30 else if t=8 then 25 else if t=2 then 15 else if t=32 then 22 else if t=9 then 11 else if t=3 then 7 else if t=16 then 8 else if t=33 then 9 else if t=10 then 4 else if t=4 then 3 else if t=40 then 6 else if t=17 then 2 else if t=34 then 3 else if t=11 then 1 else if t=5 then 1 else if t=64 then 4 else if t=24 then 1 else if t=41 then 1 else if t=35 then 1 else 0
 | 7,2,(5,1,0),t=>if t=0 then 84 else if t=1 then 30 else if t=8 then 29 else if t=2 then 5 else if t=32 then 29 else if t=9 then 6 else if t=3 then -3 else if t=16 then 6 else if t=33 then 6 else if t=10 then -1 else if t=4 then -3 else if t=40 then 6 else if t=34 then -1 else if t=11 then -1 else if t=5 then -1 else if t=64 then 6 else if t=35 then -1 else 0
 | 7,2,(7,0,0),t=>if t=0 then 15 else if t=1 then 5 else if t=8 then 5 else if t=2 then 1 else if t=32 then 5 else if t=9 then 1 else if t=16 then 1 else if t=33 then 1 else if t=40 then 1 else if t=64 then 1 else 0
 | 7,7,(0,2,1),t=>if t=48 then -1 else 0
 | 7,7,(1,0,2),t=>if t=65 then -1 else 0
 | 7,7,(1,3,0),t=>if t=25 then 1 else 0
 | 7,7,(2,1,1),t=>if t=42 then 1 else 0
 | 7,7,(3,2,0),t=>if t=19 then -1 else 0
 | 7,7,(4,0,1),t=>if t=36 then -1 else 0
 | 7,7,(5,1,0),t=>if t=13 then 1 else 0
 | 7,7,(7,0,0),t=>if t=7 then -1 else 0
 | _,_,_,_=>0
def stop(u k:ℕ):=min u (u-(u+2)/3+k)
def rules(u k:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k then
   decide (moment x (restrict (stop u k) (table u k v))=(if x=v then 1 else 0))
   else true
  else true
private theorem nA4f:rules 6 0=true :=Kq
private theorem nA4g:rules 6 1=true :=Kq
private theorem nA4h:rules 6 6=true :=Kq
private theorem nA4i:rules 7 0=true :=Kq
private theorem nA4j:rules 7 1=true :=Kq
private theorem nA4k:rules 7 2=true :=Kq
private theorem nA4l:rules 7 7=true :=Kq
theorem recoverable{u k:ℕ}(hu:u=6∨u=7){v:Tri}(hv:wt v=u):
  ∃f:Tri→ℤ,(∀x,stop u k<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→moment x f=if x=v then 1 else 0):=by
 let r:=if k<(u+2)/3 then k else u
 have hh:rules u r=true:=by
  rcases hu with rfl|rfl
  · by_cases h:k<2
    · have hr:r=k:=if_pos h
      rw[hr]
      interval_cases k
      · exact nA4f
      exact nA4g
    · rw[show r=6 from if_neg h]
      exact nA4h
  · by_cases h:k<3
    · have hr:r=k:=if_pos h
      rw[hr]
      interval_cases k
      · exact nA4i
      · exact nA4j
      exact nA4k
    · rw[show r=7 from if_neg h]
      exact nA4l
 refine⟨restrict (stop u r) (table u r v),?_,?_⟩
 · intro x he
   have hru:stop u r≤ stop u k:=by unfold stop;dsimp[r];split<;>omega
   exact if_neg (not_le.mpr (hru.trans_lt he))
 intro x hx hk
 have hy:u≤wt x+r:=by dsimp[r];split<;>omega
 have h₀:=List.all_eq_true.mp hh v (in_list (by omega))
 simp only[if_pos hv] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx hy),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def pos(x:Shape):Tri:=(x 1,x 2,x 3)
theorem pos_ord(x:Shape):wt (pos x)= ord x:=(ord_eq x).symm
theorem pos_degree(x:Shape):x.degree=x 0+size (pos x):=by
 rw[deg_eq];unfold pos size;dsimp;omega
def cell(a b c d:ℕ):Shape:=
 Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c+Finsupp.single 3 d
@[simp] theorem pos_cell (a b c d:ℕ):pos (cell a b c d)=(b,c,d):=by
 simp[cell,pos,Finsupp.single_apply]
@[simp] theorem degree_cell (a b c d:ℕ):(cell a b c d).degree=a+b+c+d:=by
 simp[deg_eq,cell,Finsupp.single_apply]
theorem cell_eq(x:Shape):cell (x 0) (x 1) (x 2) (x 3)=x:=by
 ext i
 fin_cases i<;>simp[cell,Finsupp.single_apply]
theorem cell_monomial(a b c d:ℕ)(P:Polynomial k):
  monomial (cell a b c d) P=cc P*xx 0^a*xx 1^b*xx 2^c*xx 3^d:=by
 simp only[cell,monomial_add_single]
 rw[←zero_add (Finsupp.single (0:Coord) a),monomial_add_single]
 rfl
def probe(t:ℕ)(f:Tri→ℤ):Form k →ₗ[Polynomial k] Polynomial k:=
 ∑x∈entries t (3*t) t,
  (if x.degree=t then (f (pos x):Polynomial k) else 0)•lcoeff (Polynomial k) x
theorem probe_apply(t:ℕ)(f:Tri→ℤ)(G:Form k):
  probe t f G= ∑x∈entries t (3*t) t,
   (if x.degree=t then (f (pos x):Polynomial k) else 0)*G.coeff x:=by
 simp only[probe,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
 rfl
theorem probe_monomial(t:ℕ)(f:Tri→ℤ)(x:Shape)(P:Polynomial k):
  probe t f (monomial x P)=(if x.degree=t then (f (pos x):Polynomial k) else 0)*P:=by
 rw[probe_apply]
 simp only[coeff_monomial,mul_ite,mul_zero,Finset.sum_ite_eq]
 split
 · rfl
 next h=>
  have hx:x.degree≠t:=by
   intro hx
   apply h
   apply entry.mpr
   rw[ord_eq,deg_eq] at *
   clear * - hx; omega
  rw[if_neg hx,zero_mul]
theorem probe_bound{w:ℕ}{f:Tri→ℤ}(hf:∀v,w<wt v→f v=0)
  (h:lineX α^(m+u)∣dilation α 1 G)(hq:t+w+j≤ m+u):
  localX α^j∣probe t f G:=by
 rw[probe_apply]
 apply Finset.dvd_sum
 intro x hx
 split
 next ht=>
  by_cases hw:w<ord x
  · rw[hf (pos x) ((pos_ord x).symm ▸ hw),Int.cast_zero,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)) _
 rw[zero_mul]
 exact dvd_zero _
theorem shift_pow(v:Form k)(a:Polynomial k)(n:ℕ):
  (v+cc a)^n =
   ∑r∈range (n+1),cc (a^(n-r)*n.choose r)*v^r:=by
 rw[add_pow]
 apply Finset.sum_congr rfl
 intro r _
 rw[map_mul,map_natCast,map_pow]
 ring
theorem step_pow(v w:Form k)(n:ℕ):
  (v-w)^n= ∑r∈range (n+1),cc (signBin n r:Polynomial k)*v^(n-r)*w^r:=by
 rw[sub_eq_add_neg,add_comm,add_pow]
 apply Finset.sum_congr rfl
 intro r _
 simp only[signBin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
  map_mul,map_pow,map_neg,map_one,map_natCast]
 rw[show -w=(-1:Form k)*w by ring,mul_pow]
 ring
def scalar(x:Tri):Polynomial k:=(-2)^x.2.1*6^x.2.2
theorem delta_pos(β:k)(x:Shape)(P:Polynomial k):
  delta β (monomial x P) =
   cc (P*scalar (pos x))*(xx 0+cc (Polynomial.C β))^(x 0) *
    (xx 0-xx 1)^(x 1)*(xx 1-xx 2)^(x 2)*(xx 2-xx 3)^(x 3):=by
 have he:=cell_monomial (x 0) (x 1) (x 2) (x 3) P
 rw[cell_eq] at he
 rw[he]
 simp only[delta,map_mul,map_pow,aeval_X,algHom_C,algebraMap_eq]
 simp[scalar,pos,mul_pow]
 rw[show xx 2-xx 1=(-(1:Form k))*(xx 1-xx 2) by ring,mul_pow]
 ring
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem take_step(f:Tri→ℤ)(t a b c h:ℕ)(P:Polynomial k):
  probe t f (cc P*xx 0^h*(xx 0-xx 1)^a*(xx 1-xx 2)^b*(xx 2-xx 3)^c) =
   (if h+(a+b+c)=t then P else 0)*(moment (a,b,c) f:Polynomial k):=by
 simp only[moment,Int.cast_sum,Finset.mul_sum]
 rw[step_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
 refine Finset.sum_congr rfl fun i hi=> ?_
 rw[step_pow,Finset.mul_sum,Finset.sum_mul,map_sum]
 refine Finset.sum_congr rfl fun j hj=> ?_
 rw[step_pow,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun r hr=> ?_
 rw[mem_range] at hi hj hr
 have he:cc P*xx 0^h*(cc (signBin a i)*xx 0^(a-i)*xx 1^i) *
   (cc (signBin b j)*xx 1^(b-j)*xx 2^j) *
   (cc (signBin c r)*xx 2^(c-r)*xx 3^r) =
   monomial (cell (h+(a-i)) (i+(b-j)) (j+(c-r)) r)
    (P*(signBin a i*signBin b j*signBin c r:ℤ)):=by
  rw[cell_monomial]
  simp only[pow_add,Int.cast_mul,map_mul]
  ring
 rw[he,probe_monomial,degree_cell,pos_cell]
 rw[show h+(a-i)+(i+(b-j))+(j+(c-r))+r=h+(a+b+c) by omega]
 simp only[expo,Int.cast_mul]
 split<;>ring
def shiftAmount(β:k)(t:ℕ)(x:Shape):Polynomial k:=
 ∑h∈range (x 0+1),if h+size (pos x)=t then
  (Polynomial.C β)^(x 0-h)*(x 0).choose h else 0
theorem shiftAmount_eq(β:k)(x:Shape)(j:ℕ)(P:Polynomial k):
  P*shiftAmount β (size (pos x)+j) x =
   (Polynomial.taylor (Polynomial.C β) (Polynomial.monomial (x 0) P)).coeff j:=by
 rw[shiftAmount,Polynomial.taylor_monomial,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 simp_rw [show ∀h,(h+size (pos x)=size (pos x)+j)↔j=h by intro h;omega]
 rw[Finset.sum_ite_eq]
 split
 · rfl
 next hn=>
  rw[mem_range] at hn
  rw[Nat.choose_eq_zero_of_lt (by omega:x 0<j),Nat.cast_zero,mul_zero,mul_zero,mul_zero]
theorem probe_delta(f:Tri→ℤ)(β:k)(t:ℕ)(x:Shape)(P:Polynomial k):
  probe t f (delta β (monomial x P)) =
   P*shiftAmount β t x*scalar (pos x)*(moment (pos x) f:Polynomial k):=by
 rw[delta_pos,shift_pow,shiftAmount]
 simp only[Finset.sum_mul,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun h _=> ?_
 rw[←mul_assoc,←map_mul,take_step]
 simp only[size,pos]
 split<;>ring
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
theorem cleared{a:ℕ}(hg:G∈box k a u u)(he:dilation α 0 G=lineX α^u*H)
  (x:Shape)(hx:wt (pos x)≤u):
  G.coeff x=localX α^(u-wt (pos x))*H.coeff x:=by
 have hy:=congrArg (fun P:Form k=>P.coeff x) he
 rw[dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul] at hy
 apply mul_left_cancel₀ (pow_ne_zero (ord x) (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))
 rw[←mul_assoc,←pow_add,←pos_ord x,Nat.add_sub_of_le hx]
 rwa[pos_ord]
@[simp] theorem head_pos (ν:Shape) (r:ℕ):pos (ν+Finsupp.single 0 r)=pos ν:=by
 simp[pos,Finsupp.single_apply]
theorem split_head(ν x:Shape)(hν:ν 0=0)(hx:pos x=pos ν):
  x=ν+Finsupp.single 0 (x 0):=by
 simp only[pos,Prod.mk.injEq] at hx
 ext i
 fin_cases i<;>simp[hν,hx.1,hx.2.1,hx.2.2,Finsupp.single_apply]
theorem gather(hν:ν 0=0){h:Poly}
  (he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r)):
  h=∑x∈G.support,if pos x=pos ν then Polynomial.monomial (x 0) (G.coeff x) else 0:=by
 apply Polynomial.ext;intro r
 rw[he,Polynomial.finsetSum_coeff]
 rw[Finset.sum_eq_single (ν+Finsupp.single 0 r)]
 · rw[if_pos (head_pos ..),Polynomial.coeff_monomial]
   simp[hν]
 · intro x hx hnx
   split
   next he=>
    rw[Polynomial.coeff_monomial]
    have hr:x 0≠r:=fun hr=>hnx ((split_head ν x hν he).trans (by rw[hr]))
    simp[hr,Ne.symm hr,Finsupp.single_apply]
   exact Polynomial.coeff_zero _
 · intro hx
   simp[MvPolynomial.notMem_support_iff.mp hx]
theorem taylor_sum(hν:ν 0=0){h:Poly}
  (he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))(β:k)(j:ℕ):
  (Polynomial.taylor (Polynomial.C β) h).coeff j =
   ∑x∈G.support,if pos x=pos ν then
    G.coeff x*shiftAmount β (size (pos ν)+j) x else 0:=by
 rw[gather hν he,map_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro x _
 split
 next hx=>rw[←hx,shiftAmount_eq]
 rw[map_zero,Polynomial.coeff_zero]
theorem scalar_unit[CharP k 2130706433](v:Tri):IsUnit (scalar (k:=k) v):=by
 obtain⟨s⟩:=scales_exist k
 have h2:IsUnit (2:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.A,s.left⟩
 have h6:IsUnit (6:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.B,s.right⟩
 exact(h2.neg.pow _).mul (h6.pow _)
theorem probe_diff(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:dilation α 0 G=lineX α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→moment x f=if x=pos ν then 1 else 0)
  (β:k)(j:ℕ):
  localX α^(b+1)∣probe (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*scalar (pos ν):=by
 rw[taylor_sum hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(pos_ord x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[probe_delta]
 by_cases hk:u≤wt (pos x)+b
 · rw[hf _ ho hk]
   split
   next hv=>rw[hv,Int.cast_one,mul_one,sub_self];exact dvd_zero _
   rw[Int.cast_zero,mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:localX α^(b+1)∣G.coeff x:=by
  rw[cleared hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem nb1p[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+(u+2)/3≤ν.degree+2*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 obtain⟨f,hf,hf'⟩:=recoverable (k:=z) hu h₀
 have h₁:=probe_diff hν h₀ he' hg hG hf' β j
 have h₂:m+u<(size (pos ν)+j)+stop u z+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 dsimp only[stop] at h₂
 change m≤ν.degree+z+j∧m+(u+2)/3≤ν.degree+2*z+j
 clear * - hν hw hH h₀ h₂ h₃; omega
open Scalar7109.Discs in
theorem ner7[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m):
  m≤ν.degree+level α β 1 h∧m+(u+2)/3≤ν.degree+level α β 2 h:=by
 constructor
 · obtain⟨j,hj,h⟩:=attained hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(nb1p hu hν hw hH he hm hj).1
 obtain⟨j,hj,h⟩:=attained hne α β 2
 rw[h,←add_assoc ν.degree]
 exact(nb1p hu hν hw hH he hm hj).2
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tablePlus:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,3,(0,3,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 8 else if t=3 then 4 else 0
 | 6,0,3,(1,1,1),t=>if t=0 then 48 else if t=1 then 28 else if t=8 then 12 else if t=2 then 8 else if t=9 then 4 else 0
 | 6,0,3,(2,2,0),t=>if t=0 then 36 else if t=1 then 16 else if t=2 then 4 else 0
 | 6,0,3,(3,0,1),t=>if t=0 then 24 else if t=1 then 4 else if t=8 then 4 else 0
 | 6,0,3,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,3,(6,0,0),t=>if t=0 then 4 else 0
 | 6,1,3,(0,3,0),t=>if t=0 then -40 else if t=1 then -20 else if t=8 then -12 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=3 then 4 else if t=33 then -4 else if t=4 then 4 else 0
 | 6,1,3,(1,1,1),t=>if t=0 then -120 else if t=1 then -60 else if t=8 then -44 else if t=2 then -28 else if t=32 then -32 else if t=9 then -16 else if t=3 then -12 else if t=16 then -8 else if t=33 then -8 else if t=10 then -4 else if t=4 then -4 else 0
 | 6,1,3,(2,2,0),t=>if t=0 then -180 else if t=1 then -80 else if t=8 then -48 else if t=2 then -24 else if t=32 then -48 else if t=9 then -12 else if t=33 then -12 else if t=4 then 4 else 0
 | 6,1,3,(3,0,1),t=>if t=0 then -60 else if t=1 then -20 else if t=8 then -20 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=16 then -4 else 0
 | 6,1,3,(4,1,0),t=>if t=0 then -120 else if t=1 then -40 else if t=8 then -28 else if t=2 then -8 else if t=32 then -28 else if t=9 then -4 else if t=33 then -4 else 0
 | 6,1,3,(6,0,0),t=>if t=0 then -20 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 6,2,3,(0,3,0),t=>if t=0 then -40 else if t=1 then -40 else if t=8 then -24 else if t=2 then -32 else if t=32 then -20 else if t=9 then -20 else if t=3 then -20 else if t=16 then -8 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -4 else if t=17 then -4 else if t=34 then -8 else if t=11 then -4 else 0
 | 6,2,3,(1,1,1),t=>if t=0 then 120 else if t=1 then 80 else if t=8 then 64 else if t=2 then 48 else if t=32 then 60 else if t=9 then 36 else if t=3 then 24 else if t=16 then 24 else if t=33 then 32 else if t=10 then 16 else if t=4 then 8 else if t=40 then 20 else if t=17 then 8 else if t=34 then 12 else if t=11 then 4 else 0
 | 6,2,3,(2,2,0),t=>if t=0 then 60 else if t=8 then 16 else if t=2 then -24 else if t=32 then 24 else if t=9 then -12 else if t=3 then -24 else if t=33 then -4 else if t=10 then -16 else if t=4 then -12 else if t=40 then 8 else if t=17 then -8 else if t=34 then -8 else if t=11 then -8 else 0
 | 6,2,3,(3,0,1),t=>if t=0 then 120 else if t=1 then 80 else if t=8 then 64 else if t=2 then 48 else if t=32 then 56 else if t=9 then 36 else if t=3 then 24 else if t=16 then 24 else if t=33 then 28 else if t=10 then 16 else if t=4 then 8 else if t=40 then 16 else if t=17 then 8 else if t=34 then 8 else if t=11 then 4 else 0
 | 6,2,3,(4,1,0),t=>if t=0 then 120 else if t=1 then 40 else if t=8 then 44 else if t=32 then 48 else if t=9 then 4 else if t=3 then -12 else if t=16 then 8 else if t=33 then 8 else if t=10 then -8 else if t=4 then -8 else if t=40 then 12 else if t=17 then -4 else if t=34 then -4 else if t=11 then -4 else 0
 | 6,2,3,(6,0,0),t=>if t=0 then 40 else if t=1 then 16 else if t=8 then 16 else if t=2 then 4 else if t=32 then 16 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else if t=40 then 4 else 0
 | 6,3,4,(2,2,0),t=>if t=0 then -36 else if t=1 then -20 else if t=8 then -24 else if t=2 then -8 else if t=32 then -24 else if t=9 then -12 else if t=16 then -16 else if t=33 then -12 else if t=10 then -4 else if t=4 then 4 else if t=40 then -16 else if t=17 then -8 else if t=34 then -4 else if t=5 then 4 else 0
 | 6,3,4,(3,0,1),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -16 else if t=2 then -16 else if t=32 then -16 else if t=9 then -12 else if t=3 then -12 else if t=16 then -8 else if t=33 then -12 else if t=10 then -8 else if t=4 then -8 else if t=40 then -8 else if t=17 then -4 else if t=34 then -8 else if t=11 then -4 else if t=5 then -4 else 0
 | 6,3,4,(4,1,0),t=>if t=0 then -96 else if t=1 then -60 else if t=8 then -60 else if t=2 then -32 else if t=32 then -60 else if t=9 then -32 else if t=3 then -12 else if t=16 then -32 else if t=33 then -32 else if t=10 then -12 else if t=40 then -32 else if t=17 then -12 else if t=34 then -12 else if t=5 then 4 else 0
 | 6,3,4,(6,0,0),t=>if t=0 then -40 else if t=1 then -24 else if t=8 then -24 else if t=2 then -12 else if t=32 then -24 else if t=9 then -12 else if t=3 then -4 else if t=16 then -12 else if t=33 then -12 else if t=10 then -4 else if t=40 then -12 else if t=17 then -4 else if t=34 then -4 else 0
 | 6,2,5,(4,1,0),t=>if t=0 then -50 else if t=1 then -40 else if t=8 then -28 else if t=2 then -28 else if t=32 then -20 else if t=9 then -18 else if t=3 then -16 else if t=16 then -8 else if t=33 then -10 else if t=10 then -8 else if t=4 then -6 else 0
 | 6,2,5,(6,0,0),t=>if t=0 then -30 else if t=1 then -24 else if t=8 then -16 else if t=2 then -16 else if t=32 then -12 else if t=9 then -10 else if t=3 then -8 else if t=16 then -4 else if t=33 then -6 else if t=10 then -4 else if t=4 then -2 else 0
 | 6,4,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 20 else if t=8 then 20 else if t=2 then 16 else if t=32 then 20 else if t=9 then 16 else if t=3 then 12 else if t=16 then 16 else if t=33 then 16 else if t=10 then 12 else if t=4 then 8 else if t=40 then 16 else if t=17 then 12 else if t=34 then 12 else if t=11 then 8 else if t=5 then 4 else 0
 | 6,4,5,(6,0,0),t=>if t=0 then 20 else if t=1 then 16 else if t=8 then 16 else if t=2 then 12 else if t=32 then 16 else if t=9 then 12 else if t=3 then 8 else if t=16 then 12 else if t=33 then 12 else if t=10 then 8 else if t=4 then 4 else if t=40 then 12 else if t=17 then 8 else if t=34 then 8 else if t=11 then 4 else 0
 | 7,0,3,(0,2,1),t=>if t=0 then 28 else if t=1 then 28 else if t=8 then 8 else if t=2 then 28 else if t=9 then 8 else if t=3 then 12 else if t=10 then 4 else 0
 | 7,0,3,(1,0,2),t=>if t=0 then 28 else if t=1 then 16 else if t=8 then 16 else if t=2 then 4 else if t=9 then 4 else if t=16 then 4 else 0
 | 7,0,3,(1,3,0),t=>if t=0 then 28 else if t=1 then 20 else if t=2 then 12 else if t=3 then 4 else 0
 | 7,0,3,(2,1,1),t=>if t=0 then 84 else if t=1 then 36 else if t=8 then 16 else if t=2 then 8 else if t=9 then 4 else 0
 | 7,0,3,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,3,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,3,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,3,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,3,(0,2,1),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -48 else if t=2 then 12 else if t=32 then -40 else if t=9 then -4 else if t=3 then 24 else if t=16 then -8 else if t=33 then -4 else if t=10 then 8 else if t=4 then 12 else if t=40 then -4 else if t=34 then 4 else if t=11 then 4 else 0
 | 7,1,3,(1,0,2),t=>if t=0 then -168 else if t=1 then -108 else if t=8 then -68 else if t=2 then -68 else if t=32 then -52 else if t=9 then -36 else if t=3 then -36 else if t=16 then -16 else if t=33 then -24 else if t=10 then -16 else if t=4 then -12 else if t=40 then -8 else if t=17 then -4 else if t=34 then -8 else if t=11 then -4 else 0
 | 7,1,3,(1,3,0),t=>if t=0 then -168 else if t=1 then -128 else if t=8 then -48 else if t=2 then -68 else if t=32 then -48 else if t=9 then -28 else if t=3 then -24 else if t=33 then -28 else if t=10 then -8 else if t=4 then -4 else if t=34 then -8 else 0
 | 7,1,3,(2,1,1),t=>if t=0 then -504 else if t=1 then -144 else if t=8 then -144 else if t=2 then -4 else if t=32 then -112 else if t=9 then -20 else if t=3 then 24 else if t=16 then -24 else if t=33 then -8 else if t=10 then 8 else if t=4 then 12 else if t=40 then -12 else if t=34 then 8 else if t=11 then 4 else 0
 | 7,1,3,(3,2,0),t=>if t=0 then -336 else if t=1 then -156 else if t=8 then -76 else if t=2 then -56 else if t=32 then -76 else if t=9 then -24 else if t=3 then -12 else if t=33 then -24 else if t=10 then -4 else if t=34 then -4 else 0
 | 7,1,3,(4,0,1),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -48 else if t=2 then -8 else if t=32 then -36 else if t=9 then -8 else if t=16 then -8 else if t=33 then -4 else if t=40 then -4 else 0
 | 7,1,3,(5,1,0),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -32 else if t=2 then -8 else if t=32 then -32 else if t=9 then -4 else if t=33 then -4 else 0
 | 7,1,3,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,2,3,(0,2,1),t=>if t=0 then 56 else if t=8 then 20 else if t=2 then -20 else if t=32 then 20 else if t=9 then -4 else if t=3 then -20 else if t=16 then 8 else if t=33 then -4 else if t=10 then -8 else if t=4 then -12 else if t=40 then 8 else if t=34 then -8 else if t=11 then -4 else if t=5 then -4 else if t=64 then 8 else if t=24 then 4 else if t=35 then -4 else 0
 | 7,2,3,(1,0,2),t=>if t=0 then 84 else if t=1 then 60 else if t=8 then 40 else if t=2 then 40 else if t=32 then 40 else if t=9 then 24 else if t=3 then 24 else if t=16 then 12 else if t=33 then 24 else if t=10 then 12 else if t=4 then 12 else if t=40 then 12 else if t=17 then 4 else if t=34 then 12 else if t=11 then 4 else if t=5 then 4 else if t=64 then 12 else if t=41 then 4 else if t=35 then 4 else 0
 | 7,2,3,(1,3,0),t=>if t=0 then 168 else if t=1 then 40 else if t=8 then 60 else if t=2 then -20 else if t=32 then 60 else if t=9 then 4 else if t=3 then -36 else if t=16 then 16 else if t=33 then 4 else if t=10 then -12 else if t=4 then -28 else if t=40 then 16 else if t=34 then -12 else if t=11 then -8 else if t=5 then -12 else if t=64 then 16 else if t=35 then -8 else 0
 | 7,2,3,(2,1,1),t=>if t=0 then 448 else if t=1 then 240 else if t=8 then 200 else if t=2 then 120 else if t=32 then 184 else if t=9 then 88 else if t=3 then 56 else if t=16 then 64 else if t=33 then 76 else if t=10 then 32 else if t=4 then 24 else if t=40 then 52 else if t=17 then 16 else if t=34 then 24 else if t=11 then 8 else if t=5 then 8 else if t=64 then 40 else if t=24 then 8 else if t=41 then 8 else if t=35 then 4 else 0
 | 7,2,3,(3,2,0),t=>if t=0 then 504 else if t=1 then 180 else if t=8 then 180 else if t=2 then 20 else if t=32 then 180 else if t=9 then 36 else if t=3 then -36 else if t=16 then 40 else if t=33 then 36 else if t=10 then -12 else if t=4 then -36 else if t=40 then 40 else if t=34 then -12 else if t=11 then -12 else if t=5 then -16 else if t=64 then 40 else if t=35 then -12 else 0
 | 7,2,3,(4,0,1),t=>if t=0 then 224 else if t=1 then 120 else if t=8 then 100 else if t=2 then 60 else if t=32 then 88 else if t=9 then 44 else if t=3 then 28 else if t=16 then 32 else if t=33 then 36 else if t=10 then 16 else if t=4 then 12 else if t=40 then 24 else if t=17 then 8 else if t=34 then 12 else if t=11 then 4 else if t=5 then 4 else if t=64 then 16 else if t=24 then 4 else if t=41 then 4 else if t=35 then 4 else 0
 | 7,2,3,(5,1,0),t=>if t=0 then 336 else if t=1 then 120 else if t=8 then 116 else if t=2 then 20 else if t=32 then 116 else if t=9 then 24 else if t=3 then -12 else if t=16 then 24 else if t=33 then 24 else if t=10 then -4 else if t=4 then -12 else if t=40 then 24 else if t=34 then -4 else if t=11 then -4 else if t=5 then -4 else if t=64 then 24 else if t=35 then -4 else 0
 | 7,2,3,(7,0,0),t=>if t=0 then 60 else if t=1 then 20 else if t=8 then 20 else if t=2 then 4 else if t=32 then 20 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else if t=40 then 4 else if t=64 then 4 else 0
 | 7,3,4,(1,3,0),t=>if t=0 then 28 else if t=1 then 40 else if t=8 then 20 else if t=2 then 40 else if t=32 then 16 else if t=9 then 24 else if t=3 then 32 else if t=16 then 8 else if t=33 then 20 else if t=10 then 20 else if t=4 then 20 else if t=40 then 4 else if t=17 then 8 else if t=34 then 16 else if t=11 then 12 else if t=5 then 8 else if t=24 then -4 else if t=41 then 4 else if t=18 then 4 else if t=35 then 8 else if t=12 then 4 else 0
 | 7,3,4,(2,1,1),t=>if t=0 then -168 else if t=1 then -120 else if t=8 then -100 else if t=2 then -80 else if t=32 then -96 else if t=9 then -64 else if t=3 then -48 else if t=16 then -48 else if t=33 then -60 else if t=10 then -36 else if t=4 then -24 else if t=40 then -44 else if t=17 then -24 else if t=34 then -32 else if t=11 then -16 else if t=5 then -8 else if t=64 then -40 else if t=24 then -12 else if t=41 then -20 else if t=18 then -8 else if t=35 then -12 else if t=12 then -4 else 0
 | 7,3,4,(3,2,0),t=>if t=0 then -168 else if t=1 then -60 else if t=8 then -80 else if t=32 then -88 else if t=9 then -16 else if t=3 then 24 else if t=16 then -32 else if t=33 then -24 else if t=10 then 12 else if t=4 then 24 else if t=40 then -40 else if t=34 then 4 else if t=11 then 16 else if t=5 then 12 else if t=64 then -48 else if t=24 then -12 else if t=41 then -8 else if t=18 then 8 else if t=35 then 8 else if t=12 then 8 else 0
 | 7,3,4,(4,0,1),t=>if t=0 then -168 else if t=1 then -120 else if t=8 then -100 else if t=2 then -80 else if t=32 then -92 else if t=9 then -64 else if t=3 then -48 else if t=16 then -48 else if t=33 then -56 else if t=10 then -36 else if t=4 then -24 else if t=40 then -40 else if t=17 then -24 else if t=34 then -28 else if t=11 then -16 else if t=5 then -8 else if t=64 then -32 else if t=24 then -12 else if t=41 then -16 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | 7,3,4,(5,1,0),t=>if t=0 then -252 else if t=1 then -120 else if t=8 then -124 else if t=2 then -40 else if t=32 then -128 else if t=9 then -44 else if t=16 then -48 else if t=33 then -48 else if t=10 then -4 else if t=4 then 12 else if t=40 then -52 else if t=17 then -8 else if t=34 then -8 else if t=11 then 8 else if t=5 then 8 else if t=64 then -56 else if t=24 then -12 else if t=41 then -12 else if t=18 then 4 else if t=35 then 4 else if t=12 then 4 else 0
 | 7,3,4,(7,0,0),t=>if t=0 then -80 else if t=1 then -40 else if t=8 then -40 else if t=2 then -16 else if t=32 then -40 else if t=9 then -16 else if t=3 then -4 else if t=16 then -16 else if t=33 then -16 else if t=10 then -4 else if t=40 then -16 else if t=17 then -4 else if t=34 then -4 else if t=64 then -16 else if t=24 then -4 else if t=41 then -4 else 0
 | 7,2,5,(3,2,0),t=>if t=0 then -252 else if t=1 then -160 else if t=8 then -130 else if t=2 then -90 else if t=32 then -98 else if t=9 then -70 else if t=3 then -42 else if t=16 then -48 else if t=33 then -46 else if t=10 then -30 else if t=4 then -14 else if t=40 then -24 else if t=17 then -16 else if t=34 then -14 else if t=11 then -8 else if t=5 then -2 else 0
 | 7,2,5,(4,0,1),t=>if t=0 then 42 else if t=1 then 10 else if t=8 then 15 else if t=2 then -5 else if t=32 then 11 else if t=9 then 1 else if t=3 then -9 else if t=16 then 4 else if t=33 then -1 else if t=10 then -3 else if t=4 then -7 else if t=40 then 2 else if t=34 then -3 else if t=11 then -2 else if t=5 then -3 else 0
 | 7,2,5,(5,1,0),t=>if t=0 then -252 else if t=1 then -180 else if t=8 then -134 else if t=2 then -110 else if t=32 then -102 else if t=9 then -78 else if t=3 then -54 else if t=16 then -48 else if t=33 then -54 else if t=10 then -34 else if t=4 then -18 else if t=40 then -24 else if t=17 then -16 else if t=34 then -18 else if t=11 then -8 else if t=5 then -2 else 0
 | 7,2,5,(7,0,0),t=>if t=0 then -66 else if t=1 then -50 else if t=8 then -35 else if t=2 then -31 else if t=32 then -27 else if t=9 then -21 else if t=3 then -15 else if t=16 then -12 else if t=33 then -15 else if t=10 then -9 else if t=4 then -5 else if t=40 then -6 else if t=17 then -4 else if t=34 then -5 else if t=11 then -2 else if t=5 then -1 else 0
 | 7,4,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 36 else if t=8 then 40 else if t=2 then 20 else if t=32 then 40 else if t=9 then 24 else if t=3 then 8 else if t=16 then 28 else if t=33 then 24 else if t=10 then 12 else if t=40 then 28 else if t=17 then 16 else if t=34 then 12 else if t=11 then 4 else if t=5 then -4 else if t=64 then 28 else if t=24 then 20 else if t=41 then 16 else if t=18 then 8 else if t=35 then 4 else if t=6 then -4 else 0
 | 7,4,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 24 else if t=8 then 20 else if t=2 then 20 else if t=32 then 20 else if t=9 then 16 else if t=3 then 16 else if t=16 then 12 else if t=33 then 16 else if t=10 then 12 else if t=4 then 12 else if t=40 then 12 else if t=17 then 8 else if t=34 then 12 else if t=11 then 8 else if t=5 then 8 else if t=64 then 12 else if t=24 then 4 else if t=41 then 8 else if t=18 then 4 else if t=35 then 8 else if t=12 then 4 else if t=6 then 4 else 0
 | 7,4,5,(5,1,0),t=>if t=0 then 140 else if t=1 then 96 else if t=8 then 96 else if t=2 then 60 else if t=32 then 96 else if t=9 then 60 else if t=3 then 32 else if t=16 then 60 else if t=33 then 60 else if t=10 then 32 else if t=4 then 12 else if t=40 then 60 else if t=17 then 32 else if t=34 then 32 else if t=11 then 12 else if t=64 then 60 else if t=24 then 32 else if t=41 then 32 else if t=18 then 12 else if t=35 then 12 else if t=6 then -4 else 0
 | 7,4,5,(7,0,0),t=>if t=0 then 60 else if t=1 then 40 else if t=8 then 40 else if t=2 then 24 else if t=32 then 40 else if t=9 then 24 else if t=3 then 12 else if t=16 then 24 else if t=33 then 24 else if t=10 then 12 else if t=4 then 4 else if t=40 then 24 else if t=17 then 12 else if t=34 then 12 else if t=11 then 4 else if t=64 then 24 else if t=24 then 12 else if t=41 then 12 else if t=18 then 4 else if t=35 then 4 else 0
 | _,_,_,_,_=>0
def plusRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tablePlus u k n v))=(if x=v then 4 else 0))
   else true
  else true
private theorem nu5l:plusRules 6 0 3 3=true :=Kq
private theorem nu5m:plusRules 6 1 3 2=true :=Kq
private theorem nu5n:plusRules 6 2 3 1=true :=Kq
private theorem nu5p:plusRules 6 3 4 1=true :=Kq
private theorem nu5o:plusRules 6 2 5 2=true :=Kq
private theorem nu5q:plusRules 6 4 5 1=true :=Kq
private theorem nu5A:plusRules 7 0 3 3=true :=Kq
private theorem nu5B:plusRules 7 1 3 2=true :=Kq
private theorem nu5C:plusRules 7 2 3 1=true :=Kq
private theorem nu5E:plusRules 7 3 4 1=true :=Kq
private theorem nu5D:plusRules 7 2 5 2=true :=Kq
private theorem nu5F:plusRules 7 4 5 1=true :=Kq
theorem plus_rules{u k n r:ℕ}(hu:u=6∨u=7)
  (hk:(n=3∧k<3∧r=3-k)∨(n=4∧k=3∧r=1) ∨
   n=5∧((k=2∧r=2)∨k=4∧r=1)):plusRules u k n r=true:=by
 rcases hu with rfl|rfl
 · rcases hk with ⟨rfl,hk,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · interval_cases k
     · exact nu5l
     · exact nu5m
     exact nu5n
   · exact nu5p
   · exact nu5o
   exact nu5q
 · rcases hk with ⟨rfl,hk,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · interval_cases k
     · exact nu5A
     · exact nu5B
     exact nu5C
   · exact nu5E
   · exact nu5D
   exact nu5F
theorem recover_plus{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:plusRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tablePlus u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem scalar_unit4[CharP k 2130706433](v:Tri):
  IsUnit (scalar (k:=k) v*4):=by
 obtain⟨s⟩:=scales_exist k
 have h2:IsUnit (2:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.A,s.left⟩
 rw[show(4:Polynomial k)=2*2 by norm_num]
 exact(scalar_unit _).mul (h2.mul h2)
theorem probe_plus_diff(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:dilation α 0 G=lineX α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→(wt x=u→n≤size x)→moment x f=if x=pos ν then 4 else 0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (β:k)(j:ℕ):
  localX α^(b+1)∣probe (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*(scalar (pos ν)*4):=by
 rw[taylor_sum hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(pos_ord x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[probe_delta]
 by_cases hk:u≤wt (pos x)+b
 · have he':wt (pos x)=u→n≤size (pos x):=by
    intro h₀
    apply hmin x _ ((pos_ord _).symm.trans h₀)
    have hx':=mem_support_iff.mp hx
    rw[cleared hg hG x ho,h₀,Nat.sub_self,pow_zero,one_mul] at hx'
    exact mem_support_iff.mpr hx'
   rw[hf _ ho hk he']
   split
   next hv=>rw[hv,Int.cast_ofNat,←mul_assoc,sub_self];exact dvd_zero _
   rw[Int.cast_zero,mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:localX α^(b+1)∣G.coeff x:=by
  rw[cleared hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem nB2E[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:plusRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_plus hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
