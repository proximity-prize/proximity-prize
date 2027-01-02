import ProximityPrize.SubmissionLower.YCost18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bgQ.Four
open Finset adI
variable{a w p n m k P R v r j b t x z e δ:ℕ}
theorem kbw(hv:m+P+R≤a+v)(hp:2≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-2) R+triangle (R+1)*(v*(j+2-b)):=by
 unfold tail kaz
 refine ah2 _ fun d t _ _=> ?_
 refine(kah _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)
theorem tQI(hp:2≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-2) (m-j) +
   aAq w p*(bm1 a w p m*(j+2-b)):=by
 rw[correction,correction,aAq,show(w-4)/2-(p-2)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-4-2*(p-2+1+i)=w-2*(p+1+i) by omega,
  show p-2+1+i=p+1+i-2 by omega]
 exact kbw (by unfold bm1;omega) (by omega) hb hj
theorem tQA(hp:1≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-1) (m-j) +
   aAq w p*(bm1 a w p m*(j+2-b)) +
   triangle (w-2*(p+1)+1)*triangle (bm1 a w p m-1):=by
 have h:=tQI (p:=p+1) (by omega) hw hb hj
 rw[show p+1-2=p-1 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  simp only[Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1]
 have h₂:aAq w (p+1)≤aAq w p:=by
  unfold aAq
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _=> ?_
  rw[show p+1+(i+1)=p+1+1+i by omega]
 rw[h₁]
 refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (kbv (by unfold bm1;omega))
 exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold bm1;omega))
def kbj(a w p m b r j:ℕ):=
 let v:=bm1 a w p m
 rows w p*(v*(j+2-b)) +
  (if r=1 then tri (w-2*(p+1)+1)*tri (v-1) else 0)
theorem both(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=1∨r=2):
  correction a w p m≤correction (a-b) (w-4) (p-r) (m-j)+kbj a w p m b r j:=by
 simp only[kbj,aG2 (by omega:2*p≤w),kby]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact tQA (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (2:ℕ)=1),Nat.add_zero]
   exact tQI hp (by omega) hb hj
def penalty(a w k m b j:ℕ):=
 Trim.fuS (w-3*(k+1)) (w-4-3*(k-1+1)) (Trim.arg w m a k)
  (Trim.arg (w-4) (m-j) (a-b) (k-1))
theorem kbm(b j:ℕ)(hw:4≤w)(hk:1≤k)(a m:ℕ):
  Trim.fuX (a-b) (w-4) (k-1) (m-j)≤Trim.fuX a w k m+penalty a w k m b j:=by
 unfold Trim.fuX penalty
 exact Trim.fuT (by omega) (by omega)
def biz(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-4) (k-1) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧1≤k∧2≤p∧2*(p+1)≤w∧(r=1∨r=2) ∧
   value a w k p m+12*(penalty a w k m b j+kbj a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-4) (k-1) (p-r) (m-j))
theorem biA(h:biz a w k p b r m δ j=true):
  aav a w k p m≤δ+aav (a-b) (w-4) (k-1) (p-r) (m-j):=by
 simp only[biz,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩:=h
 have x:=kbi (kbe h₁)
 have y:=kbi (kbe h₂)
 have u:=both hp hw hb hj hr
 have v:=kbm b j (by omega:4≤w) hk a m
 omega
end aaa.bgQ.Four
noncomputable section
namespace aaa.adH.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
def bhb(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (t₀=1∧u=4∧3*z≤w∧3*(z-1)≤w-4) && bgQ.Four.biz a w z p b r₀ m δ j
theorem bhc(hh:bhb b u a w z p t₀ r₀ m j δ=true):
  aml a w z p m≤δ+aml (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 simp only[bhb,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨rfl,rfl,hz,hk⟩,hh⟩:=hh
 rw[aml,aml,←bgQ.biB hz,←bgQ.biB hk]
 exact bgQ.Four.biA hh
def bhq(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=bhh (a-b) (w-u) Y₁ (m-j)+bhs a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let aaP:=bhh a w Y₀ m+δ
 decide (out≤aaP) && bhb b u a w z p t₀ r₀ m j (aaP-out)
theorem bhr(hc:Y₁≤Y₀)(h:ajh a w z p Y₀ m)
  (h':ajh (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:bhq b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  aav a w z p (a+w-Y₀) m ≤
  δ+aav (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[bhq,Bool.and_eq_true,decide_eq_true_eq,bhj] at he
 have hb:=bhc he.2
 rw[add_comm δ]
 refine bhe (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold aml at hb
 unfold bhs at he hb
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
  bhd a w z p h t && bhd (a-B) (w-4) (z-1) (p-r) v (t-j) &&
  bhq B 4 a w z p 1 r h v t j δ
def ce3(w t j:ℕ):=2*t<3*w∨2*(t-j)<3*(w-4)
instance (w t j:ℕ):Decidable (ce3 w t j):=by unfold ce3;infer_instance
def tQG(B:ℕ)(a w z p y l r t j δ:ℕ):=
 if ce3 w t j then Flat.bkk B 4 a w y l t j δ else clipped B a w z p y l r t j δ
def extra(_a _w _z _p _y _l _r _t _j:ℕ):=(0:ℕ)
def asW(B:ℕ):=
 max (262144*158+2800529*(B-2)+241*(131071*(B-2)))
  (max (262144*318+2800529*min (B-3) 5+241*(131071*(B-3)))
   (262144*397+2800529*min (B-4) 4+241*(131071*(B-4))))
def j9V(B:ℕ)(rare:Bool)(j:ℕ):ℕ:=
 if rare then 160*(B+4-j) else B-2-j
def base(B:ℕ)(rare:Bool)(l:ℕ):ℕ:=
 if rare then 160*(B+4)*262144-asW B else
  if B=10 then (if 14≤l then 524288 else 262142)
  else if B=11 then (if 14≤l then 262144 else 0) else 262144
def rate(B:ℕ)(rare:Bool):ℕ:=
 if rare then 241 else if B=10 then 2 else 1
def amv(B:ℕ)(rare:Bool)(_l _r i:ℕ):ℕ:=
 base B rare _l-rate B rare*(i-131071*B)
def alZ(B:ℕ)(rare:Bool)(f i δ:ℕ):ℕ:=
 δ+rate B rare*f*(i-131071*B)
variable{rare:Bool}
def ngb(B:ℕ)(rare:Bool)(a w z p y l r m e U f j:ℕ):=
 decide (B≤a∧4≤w∧1≤z∧r≤p∧l≤a+w-y∧j9V B rare 0*f≤U) &&
 Flat.biL (a-B) (w-4) m && biL (a-B) (w-4) (z-1) (p-r) m &&
 tQG B a w z p y l r (m-e*j) j (U-j9V B rare j*f)
def ajs(B:ℕ)(rare:Bool)(a w z p y l r m e U f:ℕ):=
 Flat.check (fun j=>
  let x:=extra a w z p y l r (m-e*j) j
  ngb B rare (a+x) w z p (y+x) l r m e U f j) (B+5)
def height(B:ℕ)(a w z p y r t j:ℕ):=
 if ce3 w t j then Flat.jXL B 4 a w y t else a+w-trim B a w z p y r t j
def column(w z t j:ℕ):=if ce3 w t j then w-4 else z
def tQy[CharP k 2130706433](B:ℕ)(H:ahI k)(α β:k)(a w z p y d N t g h l:ℕ):=
 finrank k ((atj k a w z p (a+w-y) d N).map (bmI H α β (a-B) (w-4) g h l t))
theorem tQz[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:ngb B rare a w z p Y₀ l r m e n f j=true)
  (hp:ajj α β H j)(hj:j≤(B+4))(d N:ℕ):
  tQy B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)+j9V B rare j*f≤n:=by
 simp only[ngb,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hb,hw,hz,hr,hl,hn⟩,ht⟩,hc⟩,he⟩:=h
 have hpay:=Nat.mul_le_mul_right f (show j9V B rare j≤j9V B rare 0 by unfold j9V;split_ifs<;>omega)
 suffices hh:tQy B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)≤n-j9V B rare j*f by omega
 unfold tQG at he
 unfold column height
 by_cases h0:ce3 w (m-e*j) j
 · simp only[if_pos h0] at he ⊢
   unfold tQy
   obtain⟨t,ht,hB⟩:=Flat.biM ht
   simp only[Flat.bkk,Bool.and_eq_true,decide_eq_true_eq] at he
   obtain⟨⟨hy,hi,hv⟩,hs⟩:=he
   have hc':a+w-Y₀≤Flat.jXL B 4 a w Y₀ (m-e*j):=
    Nat.sub_le_sub_left (min_le_left ..) _
   have hb':H∈frame k B 4 4 4 l:=
    bgr.mpr ⟨(bgr.mp hH).1,hu.le,(bh5 H).1.trans hu.le,
     (bh5 H).2.trans hu.le,(bgr.mp hH).2.2.2.2⟩
   have hl':atj k a w z p (a+w-Y₀) d N ≤
     frame k a w w w (Flat.jXL B 4 a w Y₀ (m-e*j)):=by
    intro P hP
    obtain⟨h₁,h₂,_,_,h₅⟩:=bgr.mp (bgv hP)
    exact bgr.mpr ⟨h₁,h₂,(bh5 P).1.trans h₂,(bh5 P).2.trans h₂,h₅.trans hc'⟩
   have hx:=bmJ hb' hb hw hw hw (hl.trans hc') hp hB
    (show m-e*j-j≤t by omega) _ hl'
   apply Nat.le_of_add_le_add_right
   refine hx.trans ?_
   unfold Flat.jXL
   rw[show a+w-Flat.bkf B 4 a w Y₀ (m-e*j)-l =
     a-B+(w-4)-(Flat.bkf B 4 a w Y₀ (m-e*j)+l-(B+4)) by omega]
   exact Flat.step_sound (Flat.bki hi) (Flat.bki hv) hs
 simp only[if_neg h0] at he ⊢
 unfold tQy
 obtain⟨t,hm,hB⟩:=biM hc
 simp only[clipped,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩:=he
 have hc':a+w-Y₀≤a+w-trim B a w z p Y₀ r (m-e*j) j:=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':atj k a w z p (a+w-Y₀) d N ≤
   frame k a w z p (a+w-trim B a w z p Y₀ r (m-e*j) j):=by
  intro P hP
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=bgr.mp (bgv hP)
  exact bgr.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
 have hx:=bmJ hH hb hw hz hr (hl.trans hc') hp hB
  (show m-e*j-j≤t by omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 rw[show a+w-trim B a w z p Y₀ r (m-e*j) j-l =
  a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by omega]
 exact bhr hs (bhk hi) (bhk hv) he
theorem tMv[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:ajs B rare a w z p Y₀ l r m e n f=true)
  (hp:ajj α β H j)(hj:j≤(B+4))(d N:ℕ):
  let x:=extra a w z p Y₀ l r (m-e*j) j
  finrank k ((atj k a w z p (a+w-Y₀) d N).map
   (bmI H α β (a+x-B) (w-4) (column w (z-1) (m-e*j) j)
    (column w (p-r) (m-e*j) j) (height B (a+x) w z p (Y₀+x) r (m-e*j) j-l) (m-e*j))) +
    j9V B rare j*f≤n:=by
 let x:=extra a w z p Y₀ l r (m-e*j) j
 have hc:ngb B rare (a+x) w z p (Y₀+x) l r m e n f j=true:=
  by unfold ajs at h;have h₀:=Flat.checked h (by omega:j<(B+5));exact h₀
 have he:=tQz hH hu hc hp hj d N
 have hi:atj k a w z p (a+w-Y₀) d N≤atj k (a+x) w z p (a+x+w-(Y₀+x)) d N:=by
  intro F hF
  refine blq.mpr fun u hu=> ?_
  obtain⟨ht,hh⟩:=blq.mp hF u hu
  obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=afH.mp ht
  exact⟨afH.mpr ⟨h₀.trans (Nat.le_add_right ..),h₁,h₂,h₃,by omega⟩,hh⟩
 unfold tQy at he
 exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hi)) _) he
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ} [CharP k 2130706433]
theorem tQx(hc:Fintype.card ι=262144)
  (hs:160*(∑i,μ i)≤asW B+241*(j-131071*B))(l r:ℕ):
  amv B true l r j≤ ∑i,j9V B true (μ i):=by
 have h (i:ι):160*(B+4)≤160*μ i+j9V B true (μ i):=by
  change 160*(B+4)≤160*μ i+160*(B+4-μ i)
  omega
 have hh:=sum_le_sum (s:=univ) fun i _=>h i
 simp only[sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
 change 160*(B+4)*262144-asW B-241*(j-131071*B)≤_
 omega
theorem tQB(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=aTw H)
  (hd:x.degree=9)(hw:x 0<7)(l r:ℕ):
  amv 9 false l r (altitude 131071 H)≤ ∑i,j9V 9 false (μ i):=by
 change 262144-1*(altitude 131071 H-1179639)≤ ∑i,(7-μ i)
 have:=bgz hi hc hp hx ht hw 131071
 omega
theorem tQC(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=9)(hu:Raw.index H=4)(hs:13≤aTw H)(l r:ℕ):
  amv 9 false l r (altitude 131071 H)≤ ∑i,j9V 9 false (μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=hs.trans_eq ht.symm
 have hd:=adW x
 rw[aei] at hz
 rw[ad8] at hw
 exact tQB hi hc hp hx ht (by omega) (by omega) l r
/-- A top-slope coefficient supplies one nonzero polynomial. At each pin where
its coefficient survives, the local precision is at most the exponent of X₀. -/
theorem tQD{M v:ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=aTw H)
  (hm:x 0+v≤M):
  262144*v+131071*x.degree*v≤(∑i,(M-μ i))+altitude 131071 H*v:=by
 let p:=fun i=>if x 0<μ i then 1 else (0:ℕ)
 have hv (i:ι):v≤(M-μ i)+p i*v:=by unfold p;split<;>simp only[one_mul,zero_mul]<;>omega
 have hh:=sum_le_sum (s:=univ) fun i _=>hv i
 simp only[sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←sum_mul] at hh
 have hr:=aLh (J:=univ) (μ:=p) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold p
  split
  · rw[pow_one];exact bgG (hp i).divides hx ht ‹_›
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.af6 131071 H x hx
 have hu:(∑i,p i)+131071*x.degree≤altitude 131071 H:=by omega
 have hz:=Nat.mul_le_mul_right v hu
 rw[Nat.add_mul] at hz
 omega
theorem tQv(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=aTw H)
  (hd:x.degree=9∧x 0≤6∨x.degree=10∧x 0≤7)
  (l r:ℕ)(hl:l<14):
  amv 10 false l r (altitude 131071 H)≤ ∑i,j9V 10 false (μ i):=by
 rw[amv,show base 10 false l=262142 by simp[base,show ¬14≤l by omega]]
 change 262142-2*(altitude 131071 H-1310710)≤ ∑i,(8-μ i)
 rcases hd with ⟨hd,hw⟩|⟨hd,hw⟩
 · have:=tQD (M:=8) (v:=2) hi hc hp hx ht (by omega)
   omega
 have:=bgz hi hc hp hx ht (by omega:x 0<8) 131071
 omega
theorem tQF(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=10)(hu:Raw.index H=4)(hs:13≤aTw H)(r:ℕ):
  amv 10 false (aTw H) r (altitude 131071 H)≤ ∑i,j9V 10 false (μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 have hd:=adW x
 rw[aei] at hz
 rw[ad8] at hw
 by_cases hl:14≤aTw H
 · rw[amv,show base 10 false (aTw H)=524288 by simp[base,hl]]
   change 524288-2*(altitude 131071 H-1310710)≤ ∑i,(8-μ i)
   have:=tQD (M:=8) (v:=2) hi hc hp hx ht (by omega)
   omega
 exact tQv hi hc hp hx ht (by omega) _ r (by omega)
theorem tQw(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=11)(hu:Raw.index H=4)(hl:altitude 131071 H≤1505000)(r:ℕ):
  amv 11 false (aTw H) r (altitude 131071 H)≤ ∑i,j9V 11 false (μ i):=by
 by_cases hs:14≤aTw H
 · rw[amv,show base 11 false (aTw H)=262144 by simp[base,hs]]
   change 262144-1*(altitude 131071 H-1441781)≤ ∑i,(9-μ i)
   have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
   obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight slope y)
   have ht:Finsupp.weight slope x=aTw H:=he.symm
   have ha:x.degree≤H.totalDegree:=le_totalDegree hx
   have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   have hz:=ht
   have hd:=adW x
   rw[aei] at hz
   rw[ad8] at hw
   by_cases hd':x.degree=11
   · have:=bgz hi hc hp hx ht (by omega:x 0<9) 131071
     omega
   have:=tQD (M:=9) (v:=3) hi hc hp hx ht (by omega)
   omega
 simp[amv,base,hs]
theorem tQH(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=11)(hu:Raw.index H=3)(hl:altitude 131071 H≤1459781)
  (hs:14≤aTw H):244144≤ ∑i,(9-μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 have hd:=adW x
 rw[aei] at hz
 rw[ad8] at hw
 have:=bgz hi hc hp hx ht (by omega:x 0<9) 131071
 omega
theorem tQu(hu:Raw.index H=4):bgm.bgp H≤1:=by
 refine Finset.sup_le fun x hx=> ?_
 have hh:adI.ord x≤4:=(show adI.ord x≤Raw.index H from
  Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
 rw[bgm.aem]
 rw[ad8] at hh
 omega
theorem bii(hu:Raw.index H=4)(htop:bgm.bgp H=1):
  aag.aeA H=1∨aag.aeA H=2:=by
 have hlo:1≤aag.aeA H:=by
  rw[←htop]
  refine Finset.sup_le fun x hx=> ?_
  have hj:Finsupp.weight aag.tag x≤aag.aeA H:=
   Finset.le_sup (f:=Finsupp.weight aag.tag) hx
  rw[bgm.aem]
  rw[aag.aem] at hj
  omega
 have hhi:aag.aeA H≤2:=by
  refine Finset.sup_le fun x hx=> ?_
  have hh:adI.ord x≤4:=(show adI.ord x≤Raw.index H from
   Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw[aag.aem]
  rw[ad8] at hh
  omega
 omega
def aTh(B:ℕ)(a w z p y l r N i δ:ℕ):=
 δ+volume (a-B) (w-4) (z-1) (p-r) (a+w-y-l) 131071 (N-i) <
  volume a w z p (a+w-y) 131071 N
def ticket(B:ℕ)(rare:Bool)(a w z p y l r m e U f i δ:ℕ):=
 ajs B rare a w z p y l r m e U f && decide (
  262144*U≤δ+base B rare l*f)
theorem separate(hh:Raw.Atom R H)(hi:Function.Injective pin)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hb:H.totalDegree=B)(hu:Raw.index H=4)(ht:bgm.bgp H=1)
  (hr:aag.aeA H=r)(hs:aTw H=l)
  (hP:amv B rare l r (altitude 131071 H)≤ ∑i,j9V B rare (μ i))
  (hm:ticket B rare a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
  (hg:aTh B a w z p Y₀ l r q (altitude 131071 H) (alZ B rare f (altitude 131071 H) δ)):
  ∃F∈awu k a w w 131071 q,¬H∣F∧aKr pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k B 4 1 r l:=
  bgr.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
 rw[ticket,Bool.and_eq_true,decide_eq_true_eq] at hm
 have h₀:volume a w z p (a+w-Y₀) 131071 q≤alZ B rare f (altitude 131071 H) δ +
   finrank k (bmL pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q):=by
  let col₁ i:=column w (z-1) (m-e*μ i) (μ i)
  let col₂ i:=column w (p-r) (m-e*μ i) (μ i)
  let dx i:=extra a w z p Y₀ l r (m-e*μ i) (μ i)
  let col₃ i:=height B (a+dx i) w z p (Y₀+dx i) r (m-e*μ i) (μ i)-l
  let g (i:ι):=bmI H (pin i) (msg i) (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
   (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  let S:=atj k a w z p (a+w-Y₀) 131071 q
  have ha:=aHb (V:=atj k a w z p (a+w-Y₀) 131071 q)
   (W:=bmL pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
    intro F hF ha
    refine bmH.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=bmK.mp (ha i)
    exact⟨G,hg⟩)
  rw[bln] at ha
  refine ha.trans (Nat.add_le_add_right ?_ _)
  have hlocal:(∑i,finrank k (S.map (g i)))+(∑i,j9V B rare (μ i))*f≤262144*n:=by
   rw[sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
   refine sum_le_sum fun i _=>tMv hf hu hm.1 (hp i) ?_ 131071 q
   have:=aHV hh (hp i).divides
   omega
  have hsum:=Nat.mul_le_mul_right f hP
  have ad4:=hm.2
  change (∑i,finrank k (S.map (g i)))≤alZ B rare f (altitude 131071 H) δ
  have hbase:base B rare l≤amv B rare l r (altitude 131071 H) +
    rate B rare*(altitude 131071 H-131071*B):=by unfold amv;omega
  have hfee:=Nat.mul_le_mul_right f hbase
  rw[Nat.add_mul,show rate B rare*(altitude 131071 H-131071*B)*f =
   rate B rare*f*(altitude 131071 H-131071*B) by ring] at hfee
  unfold alZ
  omega
 by_contra! h
 have he:bmL pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
   bmX H a w z p (a+w-Y₀) 1 r l 131071 q:=by
  intro F hF
  obtain⟨hS,hc⟩:=bmH.mp hF
  apply bmV (.inl ht) (.inl hr) (.inl hs) hS
  by_contra hn
  exact h F (blp hS) hn hc
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=ahI k) he).trans (bmY ..)
 rw[hb,hu] at h₁
 exact(show ¬ volume a w z p (a+w-Y₀) 131071 q≤_ from Nat.not_le.mpr hg)
  (h₀.trans (Nat.add_le_add_left h₁ _))
def tQE(a w z p l:ℕ):=
 biN a w z p && bhd a w z p (a+w-l) 0
theorem aFJ(ha:131071*a≤n)(hb:tQE a w z p l=true):
  volume a w z p l 131071 n+131071*bjE a w z p l =
  n*bjC a w z p l:=by
 rw[tQE,Bool.and_eq_true] at hb
 have hf:=(bhk hb.2).toFit
 have hm:=biO hb.1
 rw[bjF hf hm,bjD hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
 have he:=sum_congr (s₁:=tiles a w z p l) (s₂:=tiles a w z p l) rfl
  (f:=fun x:Shape=>n-131071*x.degree+131071*x.degree) (g:=fun _=>n)
  (fun x hx=>Nat.sub_add_cancel ((Nat.mul_le_mul_left 131071 (afH.mp hx).1).trans ha))
 rw[he,sum_const,smul_eq_mul,mul_comm]
def dNp(B:ℕ)(a w z p y l r N i δ:ℕ):=
 let L:=a+w-y
 tQE a w z p L && tQE (a-B) (w-4) (z-1) (p-r) (L-l) &&
 decide (131071*a≤N∧131071*(a-B)≤N-i ∧
  δ+(N-i)*bjC (a-B) (w-4) (z-1) (p-r) (L-l)+131071*bjE a w z p L <
  N*bjC a w z p L+131071*bjE (a-B) (w-4) (z-1) (p-r) (L-l))
theorem dNq(h:dNp B a w z p Y₀ l r n i δ=true):
  aTh B a w z p Y₀ l r n i δ:=by
 simp only[dNp,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hg⟩,ha,hb,h⟩:=h
 have h₁:=aFJ ha hf
 have h₂:=aFJ hb hg
 unfold aTh
 omega
end aaa.adH.Four
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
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
 have he:=aaa.abm.aNl (P.map ι)
  (show(derivative (P.map ι)).natDegree≤b-1 by
   simpa only[hdeg] using natDegree_derivative_le (P.map ι)) (ι t)
 rwa[hdeg] at he
theorem beW{A:Matrix (Fin n) (Fin n) (Polynomial k)}(r c:Fin n→ℕ)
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
theorem fQS{A:Matrix (Fin n) (Fin n) (Polynomial k)}(r c:Fin n→ℕ)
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
theorem tLb (hp : top P z) (hb : 0<b) (hu : b≤9) (hz : 131071*b ≤ z) :
    (res P b).natDegree ≤ fee b z := by
  let r (i : Fin (b+(b-1))) := 131071*i.val
  let c (j : Fin (b+(b-1))) : ℕ := j.addCases
    (fun x : Fin b => z-131071+131071*x.val) (fun x : Fin (b-1) => z+131071*x.val)
  apply fQS r c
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
        omega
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
theorem tLO{w r c:List ℕ}(hl:lower t P b w)(h:valid b e w r c):
  t^e∣res P b:=by
 apply beW (fun i=>r.getD i.val 0) (charge b c) _ h.1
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
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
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
theorem fQ1{b:ℤ}(h:low g u (P*Q) b)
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
def fQY(k:Type)[Field k]:Gauge k where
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
def tLq(α:k)(v:ℕ):Gauge k where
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
theorem fEC:weight P≤z↔top P z:=by
 simp only[weight,Finset.sup_le_iff,mem_support_iff,top]
theorem degree_le(h:P≠0):131071*P.natDegree≤weight P:=by
 have hh:=(fEC.mp le_rfl:top P (weight P)) _ (show P.coeff P.natDegree≠0 by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h)
 omega
theorem aia(hp:P≠0)(hq:Q≠0):
  weight P+weight Q≤weight (P*Q):=by
 have h:low (fQY k) (-131071) (P*Q) (-(weight (P*Q):ℤ)):=by
  intro i hi
  have:=(fEC.mp le_rfl:top (P*Q) (weight (P*Q))) i hi
  simp only[fQY]
  omega
 obtain⟨i,hi,he⟩:=P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
  (fun i=>(P.coeff i).natDegree+131071*i)
 obtain⟨j,hj,hf⟩:=Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
  (fun i=>(Q.coeff i).natDegree+131071*i)
 have hs:=fQ1 _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
 simp only[fQY] at hs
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
theorem dWD(hg:Irreducible G)(hd:0<G.natDegree)(hu:G.natDegree≤9):
  res G G.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hg hd).irreducible_iff_irreducible_map_fraction_map (K:=K')).mp hg
 have hc:=aaa.abm.aMP hm (by rw[natDegree_map_eq_of_injective hi];omega)
 intro he
 have hx:=aaa.abm.aNi hm.ne_zero (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
def tr(P:Biv k)(f:Polynomial k):Polynomial k:=
 P.coeff (P.natDegree-1)+(P.natDegree:Polynomial k)*P.leadingCoeff*f
theorem fQR(hd:0<P.natDegree)(f:Polynomial k):
  (taylor f P).coeff (P.natDegree-1)=tr P f:=by
 have hh:(hasseDeriv (P.natDegree-1) P).natDegree<2:=
  (natDegree_hasseDeriv_le ..).trans_lt (by omega)
 rw[taylor_coeff,eval_eq_sum_range' hh,Finset.sum_range_succ,Finset.sum_range_one]
 simp only[hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,
  Nat.add_comm 1 (P.natDegree-1),Nat.sub_add_cancel hd,coeff_natDegree]
 unfold tr
 rw[←Nat.choose_symm (Nat.sub_le P.natDegree 1),Nat.sub_sub_self hd,Nat.choose_one_right]
theorem tLP(hp:P≠0)(hd:0<P.natDegree)(f:Polynomial k)(hf:f.natDegree≤131071):
  (tr P f).natDegree+131071*P.natDegree≤weight P+131071:=by
 have ht:top P (weight P):=fEC.mp le_rfl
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
theorem tK9(hp:P≠0):
  P.leadingCoeff.natDegree+131071*P.natDegree≤weight P:=by
 have ht:top P (weight P):=fEC.mp le_rfl
 have h₁:=ht _ (show P.coeff P.natDegree≠0 by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
 rwa[coeff_natDegree] at h₁
def bhv(α:k)(P:Biv k):=rootMultiplicity α P.leadingCoeff
variable{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def tKr(pin msg:ι→k)(P:Biv k):Prop:=
 ∃f:Polynomial k,f.natDegree≤131071∧tr P f≠0 ∧
  178276≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)
theorem total{f:Polynomial k}(hi:Function.Injective pin)(hn:f≠0):
  (∑i,rootMultiplicity (pin i) f)≤f.natDegree:=
 aaa.adI.aLh hi hn (fun i _=>pow_rootMultiplicity_dvd f (pin i))
theorem dHd(hd:0<G.natDegree)(hn:tr G f≠0){b:ℕ}
  (hl:b≤bhv α G+1)
  (hh:(Polynomial.X-C α)^b∣(taylor (C β) G).coeff (G.natDegree-1)):
  b≤rootMultiplicity α (tr G f)+(if f.eval α=β then 0 else 1:ℕ):=by
 rw[fQR hd] at hh
 let δ:ℕ:=if f.eval α=β then 1 else 0
 have hev:(Polynomial.X-C α)^δ∣f-C β:=by
  unfold δ
  split
  next h=>
   rw[pow_one,dvd_iff_isRoot]
   change eval α (f-C β)=0
   rw[eval_sub,eval_C,h,sub_self]
  rw[pow_zero];exact one_dvd _
 have hv:(Polynomial.X-C α)^(bhv α G+δ)∣tr G f-tr G (C β):=by
  rw[tr,tr,add_sub_add_left_eq_sub,←mul_sub,mul_assoc,pow_add]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_rootMultiplicity_dvd ..) hev) _
 have hs:=dvd_add ((pow_dvd_pow _ (min_le_right b _)).trans hv)
  ((pow_dvd_pow _ (min_le_left b (bhv α G+δ))).trans hh)
 rw[sub_add_cancel] at hs
 have ht:=(le_rootMultiplicity_iff hn).mpr hs
 unfold δ at ht
 split_ifs at ht ⊢<;>omega
def abe(α β:k)(G:Biv k)(f:Polynomial k):=
 rootMultiplicity α (tr G f)+(if f.eval α=β then 0 else 1:ℕ)
theorem dZN(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:G≠0)(hd:0<G.natDegree)(hf:f.natDegree≤131071)(hn:tr G f≠0)
  (hm:178276≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)):
  (∑i,abe (pin i) (msg i) G f)+131071*G.natDegree≤weight G+214939:=by
 have h₀:(∑i,if f.eval (pin i)=msg i then 0 else 1:ℕ) +
   (∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)=262144:=by
  rw[←sum_add_distrib]
  calc
   _= ∑_i:ι,(1:ℕ):=by refine sum_congr rfl fun i _=> ?_;split<;>rfl
   _=_:=by simp[hc]
 have he:=total hi hn
 have hh:=tLP hg hd f hf
 unfold abe
 rw[sum_add_distrib]
 omega
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
/-- Minimum order after translating the second variable by the received value. -/
def level(α β:k)(v:ℕ)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i}
theorem db3(h:(taylor (C β) P).coeff i≠0)(α:k)(v:ℕ):
  level α β v P≤v*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem c5L(hp:P≠0)(α β:k)(v:ℕ):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   level α β v P=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i})
 exact⟨_,_,hi,rfl⟩
theorem dPW(hp:P≠0)(hq:Q≠0)(α β:k)(v:ℕ):
  level α β v (P*Q)≤level α β v P+level α β v Q:=by
 obtain⟨i,hi,he⟩:=c5L hp α β v
 obtain⟨j,hj,hf⟩:=c5L hq α β v
 have hl:low (tLq α v) 1 (taylor (C β) P*taylor (C β) Q)
   (level α β v (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[tLq,one_mul]
  exact_mod_cast db3 hb α v
 have hx:=fQ1 _ _ hl i j hi hj
 simp only[tLq,one_mul] at hx
 omega
theorem fQZ(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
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
  have hx:=db3 he α 2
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
theorem dbR(hp:P≠0)(α β:k):
  level α β 1 P≤level α β 2 P∧level α β 2 P≤2*level α β 1 P:=by
 obtain⟨i,hi,he⟩:=c5L hp α β 1
 obtain⟨j,hj,hf⟩:=c5L hp α β 2
 have:=db3 hi α 2
 have:=db3 hj α 1
 omega
theorem fQQ(hh:h≤level α β 2 G)(hr:r≤level α β 1 G)
  (hi:b=0∨2*(b-1)+i<h∨b-1+i<r):
  (Polynomial.X-C α)^b∣(taylor (C β) G).coeff i:=by
 by_cases hx:(taylor (C β) G).coeff i=0
 · rw[hx];exact dvd_zero _
 have:=db3 hx α 2
 have:=db3 hx α 1
 exact(le_rootMultiplicity_iff hx).mp (by omega)
theorem fRb(hd:0<G.natDegree)(hn:tr G f≠0)
  (hh:G.natDegree≤level α β 2 G):1≤abe α β G f:=
 dHd hd hn (Nat.succ_pos _) (fQQ hh le_rfl (by omega))
theorem tLa{w R S:List ℕ}(hh:h≤level α β 2 G)(hr:r≤level α β 1 G)
  (hd:G.natDegree=d)(hn:res G G.natDegree≠0)
  (hw:∀i:Fin (d+1),let b:=w.getD i.val 0
     b=0∨2*(b-1)+i.val<h∨b-1+i.val<r)
  (hv:valid d b w R S):
  b≤rootMultiplicity α (res G G.natDegree):=by
 apply(le_rootMultiplicity_iff hn).mpr
 rw[hd,←move hd (C β)]
 exact tLO (fun i hi=>fQQ hh hr (hw ⟨i,by omega⟩)) hv
/-- Each linear factor pays through its trace. Higher degree irreducible factors
also pay through the resultant with their derivative. -/
def tLm(α β:k)(G:Biv k):=6*level α β 2 G+6*level α β 1 G
def tLn(α β:k)(G:Biv k):=9*level α β 2 G+3*level α β 1 G
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem tLr(hg:Irreducible G)(hd:G.natDegree=1)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tLm α β G≤0+12*abe α β G f+0*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 omega
theorem tLs(hg:Irreducible G)(hd:G.natDegree=2)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  2*tLm α β G≤24+0*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   by_cases r1:1≤level α β 1 G
   · have hx:1≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLt(hg:Irreducible G)(hd:G.natDegree=3)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  6*tLm α β G≤120+24*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLu(hg:Irreducible G)(hd:G.natDegree=4)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  6*tLm α β G≤144+24*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLv(hg:Irreducible G)(hd:G.natDegree=5)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  6*tLm α β G≤168+0*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0,0,0]) (R:=[2,1,1,0,0,0,0,0,0]) (S:=[1,0,0,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLw(hg:Irreducible G)(hd:G.natDegree=6)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  8*tLm α β G≤276+12*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0,0,0]) (R:=[3,2,2,1,1,0,0,0,0,0,0]) (S:=[1,1,0,0,0,0,1,0,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLy(hg:Irreducible G)(hd:G.natDegree=7)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  26*tLm α β G≤1008+0*abe α β G f+36*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,0,1,0,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLz(hg:Irreducible G)(hd:G.natDegree=8)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  10*tLm α β G≤432+0*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,0,1,1,0,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLA(hg:Irreducible G)(hd:G.natDegree=9)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLm α β G≤600+12*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLm
 by_cases h9:9≤level α β 2 G
 · have xh:level α β 2 G=9:=by omega
   by_cases r9:9≤level α β 1 G
   · have hx:72≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[9,8,7,6,5,4,3,2,1,0]) (R:=[16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[8,7,6,5,4,3,2,1,0,7,6,5,4,3,2,1,0]) h9 r9 hd hz
       Kq Kq
     omega
   by_cases r8:8≤level α β 1 G
   · have hx:57≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[7,6,5,4,3,2,1,0,0,6,5,4,3,2,1,0,0]) h9 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:46≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[6,5,4,3,2,1,1,0,0,5,4,3,2,1,1,0,0]) h9 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:39≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,2,1,1,0,0,4,3,2,2,1,1,0,0]) h9 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:36≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,4,3,3,2,2,1,1,0]) (R:=[8,7,7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,3,2,2,1,1,0,0,3,3,2,2,1,1,0,0]) h9 r5 hd hz
       Kq Kq
     omega
   omega
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,0,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[7,6,5,4,3,2,1,0,0,6,5,4,3,2,1,0,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[6,5,4,3,2,1,0,0,0,5,4,3,2,1,0,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,1,0,0,0,4,3,2,1,1,0,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,3,2,2,1,1,0,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,2,1,1,0,0,0,3,2,2,1,1,0,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,4,3,3,2,2,1,1,0,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,3,2,2,1,1,0,0,0,3,2,2,1,1,0,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[6,5,4,3,2,1,0,0,0,5,4,3,2,1,0,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,0,4,3,2,1,0,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,0,3,2,1,1,0,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,0,2,2,1,1,0,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,0,4,3,2,1,0,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,0,3,2,1,0,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,0,2,1,1,0,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,0,2,1,1,0,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,0,3,2,1,0,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,0,2,1,0,0,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   omega
 omega
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem tLB(hg:Irreducible G)(hd:G.natDegree=1)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tLn α β G≤0+12*abe α β G f+0*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 omega
theorem tLC(hg:Irreducible G)(hd:G.natDegree=2)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  4*tLn α β G≤48+24*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   by_cases r1:1≤level α β 1 G
   · have hx:1≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLD(hg:Irreducible G)(hd:G.natDegree=3)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLn α β G≤264+96*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLE(hg:Irreducible G)(hd:G.natDegree=4)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  4*tLn α β G≤96+0*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLF(hg:Irreducible G)(hd:G.natDegree=5)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLn α β G≤456+72*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLG(hg:Irreducible G)(hd:G.natDegree=6)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLn α β G≤528+72*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLH(hg:Irreducible G)(hd:G.natDegree=7)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLn α β G≤600+48*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLI(hg:Irreducible G)(hd:G.natDegree=8)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLn α β G≤648+48*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tLJ(hg:Irreducible G)(hd:G.natDegree=9)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  12*tLn α β G≤696+24*abe α β G f+12*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tLn
 by_cases h9:9≤level α β 2 G
 · have xh:level α β 2 G=9:=by omega
   by_cases r9:9≤level α β 1 G
   · have hx:72≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[9,8,7,6,5,4,3,2,1,0]) (R:=[16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[8,7,6,5,4,3,2,1,0,7,6,5,4,3,2,1,0]) h9 r9 hd hz
       Kq Kq
     omega
   by_cases r8:8≤level α β 1 G
   · have hx:57≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[7,6,5,4,3,2,1,0,0,6,5,4,3,2,1,0,0]) h9 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:46≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[6,5,4,3,2,1,1,0,0,5,4,3,2,1,1,0,0]) h9 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:39≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,2,1,1,0,0,4,3,2,2,1,1,0,0]) h9 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:36≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,4,3,3,2,2,1,1,0]) (R:=[8,7,7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,3,2,2,1,1,0,0,3,3,2,2,1,1,0,0]) h9 r5 hd hz
       Kq Kq
     omega
   omega
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,0,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[7,6,5,4,3,2,1,0,0,6,5,4,3,2,1,0,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[6,5,4,3,2,1,0,0,0,5,4,3,2,1,0,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,1,0,0,0,4,3,2,1,1,0,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,3,2,2,1,1,0,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,2,1,1,0,0,0,3,2,2,1,1,0,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,4,3,3,2,2,1,1,0,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,3,2,2,1,1,0,0,0,3,2,2,1,1,0,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[6,5,4,3,2,1,0,0,0,5,4,3,2,1,0,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,0,4,3,2,1,0,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,0,3,2,1,1,0,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,0,2,2,1,1,0,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,0,4,3,2,1,0,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,0,3,2,1,0,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,0,2,1,1,0,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,0,2,1,1,0,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,0,3,2,1,0,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   omega
 omega
end ce2.ce0
end
namespace ce2.ce0
namespace tLg
def left:ℕ→ℕ
 | 0=>0
 | 1=>219990
 | 2=>24
 | 3=>597654
 | 4=>859804
 | 5=>786482
 | 6=>1108904
 | 7=>1270458
 | 8=>1258368
 | 9=>1525749
 | _=>0
def right:ℕ→ℕ
 | 0=>0
 | 1=>0
 | 2=>63252
 | 3=>535302
 | 4=>692940
 | 5=>976186
 | 6=>1280492
 | 7=>1417062
 | 8=>1721364
 | 9=>1857930
 | _=>0
def possible:ℕ→ List (ℕ×ℕ)
 | 0=>[(0,0)]
 | 1=>[(219990,0)]
 | 2=>[(24,63252),(439980,0)]
 | 3=>[(597654,535302),(659970,0)]
 | 4=>[(859804,692940),(879960,0)]
 | 5=>[(786482,976186),(1079794,692940),(1099950,0)]
 | 6=>[(1108904,1280492),(1195308,1070604),(1299784,692940),(1319940,0)]
 | 7=>[(1270458,1417062),(1328894,1280492),(1457458,1228242),(1519774,692940),(1539930,0)]
 | 8=>[(1258368,1721364),(1384136,1511488),(1490448,1417062),(1719608,1385880),(1739764,692940),(1759920,0)]
 | 9=>[(1525749,1857930),(1706558,1815794),(1792962,1605906),(1939598,1385880),(1959754,692940),(1979910,0)]
 | _=>[]
private theorem compose:∀a b:Fin 10,a.val+b.val≤9 →
  ((possible b.val).all fun p=>
   (possible (a.val+b.val)).any fun q=>
    decide (left a.val+p.1≤q.1∧right a.val+p.2≤q.2))=true:=by
 decide+kernel
private theorem finish:∀n:Fin 10,
  ((possible n.val).all fun p=>decide (
   (100*(18*(9*131071)+p.1+12*262144)≤12*832*262144 ∨
    100*(21*(9*131071)+p.2+6*262144)≤12*832*262144+100*173223*n.val) ∧
   (n.val≤5→p.1≤2*539897 ∨
    3*(7*131071+124290)+p.2≤2*539897+6*262144+173223*n.val)))=true:=by
 decide+kernel
def gaW(d w l r:ℕ):Prop:=
 ∃p∈possible d,l≤18*w+p.1∧r+173223*d≤21*w+p.2
theorem tLL{d w l r:ℕ}(hd:d=0)(hl:l≤18*w)(hr:r≤21*w):
  gaW d w l r:=by
 subst d
 exact⟨(0,0),by decide,by simpa using hl,by simpa using hr⟩
theorem tLK{a b w w₁ w₂ l l₁ l₂ r r₁ r₂:ℕ}(h:a+b≤9)
  (hx:l₁≤18*w₁+left a∧r₁+173223*a≤21*w₁+right a)
  (hy:gaW b w₂ l₂ r₂)
  (hw:w₁+w₂≤w)(hl:l≤l₁+l₂)(hr:r≤r₁+r₂):gaW (a+b) w l r:=by
 obtain⟨p,hp,hu,hv⟩:=hy
 have hq:=List.all_eq_true.mp (compose ⟨a,by omega⟩ ⟨b,by omega⟩ h) p hp
 obtain⟨q,hm,he⟩:=List.any_eq_true.mp hq
 have hh:left a+p.1≤q.1∧right a+p.2≤q.2:=of_decide_eq_true he
 exact⟨q,hm,by omega,by omega⟩
theorem tLj{d w l r s m:ℕ}(hd:d≤9)(h:gaW d w l r)
  (hw:w≤9*131071+s)(hl:12*m≤l+12*262144)(hr:12*m≤r+6*262144):
  100*m≤832*262144+175*s:=by
 obtain⟨p,hp,hu,hv⟩:=h
 have hf:=of_decide_eq_true (List.all_eq_true.mp (finish ⟨d,by omega⟩) p hp)
 have hc:=hf.1
 simp only at hc
 omega
theorem tLi{d w l r s m:ℕ}(hd:d≤5)(h:gaW d w l r)
  (hw:w≤7*131071+s)(hs:s≤124290)
  (hl:12*m≤l+24*262144)(hr:12*m≤r+18*262144):
  6*m≤12*262144+63*131071+539897+9*s:=by
 obtain⟨p,hp,hu,hv⟩:=h
 have hf:=of_decide_eq_true (List.all_eq_true.mp (finish ⟨d,by omega⟩) p hp)
 have hc:=hf.2 hd
 simp only at hc
 omega
end tLg
end ce2.ce0
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem tLk(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0):
  (∑i,tLm (pin i) (msg i) P)≤18*weight P:=by
 have hh (i:ι):tLm (pin i) (msg i) P ≤
   18*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=db3 ht (pin i) 1
  have h₂:=db3 ht (pin i) 2
  rw[hc] at h₁ h₂
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  unfold tLm
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 have:=total hi (leadingCoeff_ne_zero.mpr hp)
 have:=tK9 hp
 omega
theorem tLl(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0):
  (∑i,tLn (pin i) (msg i) P)≤21*weight P:=by
 have hh (i:ι):tLn (pin i) (msg i) P ≤
   21*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=db3 ht (pin i) 1
  have h₂:=db3 ht (pin i) 2
  rw[hc] at h₁ h₂
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  unfold tLn
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 have:=total hi (leadingCoeff_ne_zero.mpr hp)
 have:=tK9 hp
 omega
variable(K':Type)[Field K'][Algebra (Polynomial k) K'][IsFractionRing (Polynomial k) K']
 [CharP K' 2130706433]
include K' in
theorem tLN(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:Irreducible G)(hu:G.natDegree≤9)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F):
  (∑i,tLm (pin i) (msg i) G)≤18*weight G+tLg.left G.natDegree ∧
  (∑i,tLn (pin i) (msg i) G)+173223*G.natDegree≤21*weight G+tLg.right G.natDegree:=by
 by_cases hz:G.natDegree=0
 · have u:=tLk (msg:=msg) hi hg.ne_zero hz
   have v:=tLl (msg:=msg) hi hg.ne_zero hz
   simpa only[hz,tLg.left,tLg.right,Nat.mul_zero,Nat.add_zero] using And.intro u v
 have hd:0<G.natDegree:=by omega
 have hv:=dWD K' hg hd hu
 obtain⟨f,hf,ht,hm⟩:=hn G hg.ne_zero hd hu
 have h₁:=dZN hi hc hg.ne_zero hd hf ht hm
 have h₂:=(total hi hv).trans (tLb (fEC.mp le_rfl:top G (weight G)) hd hu
  (degree_le hg.ne_zero))
 have h₃:=degree_le hg.ne_zero
 have cases:G.natDegree=1∨G.natDegree=2∨G.natDegree=3∨G.natDegree=4 ∨
   G.natDegree=5∨G.natDegree=6∨G.natDegree=7∨G.natDegree=8∨G.natDegree=9:=by omega
 rcases cases with h|h|h|h|h|h|h|h|h
 · have u:=sum_le_sum (s:=univ) fun j _=>tLr hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLB hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLs hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLC hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLt hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLD hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLu hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLE hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLv hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLF hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLw hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLG hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLy hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLH hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLz hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLI hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
 · have u:=sum_le_sum (s:=univ) fun j _=>tLA hg h hv ht (pin j) (msg j)
   have v:=sum_le_sum (s:=univ) fun j _=>tLJ hg h hv ht (pin j) (msg j)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at u v
   rw[h] at h₁ h₂ h₃ u v ⊢
   norm_num[fee] at h₂
   simp only[tLg.left,tLg.right]
   omega
include K' in
theorem tLM(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤9)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F):
  tLg.gaW P.natDegree (weight P)
   (∑i,tLm (pin i) (msg i) P) (∑i,tLn (pin i) (msg i) P):=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu'=>
  have h:=natDegree_eq_zero_of_isUnit hu'
  exact tLg.tLL h (tLk hi hp h) (tLl hi hp h)
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hu ⊢
  have h₁:=tLN K' hi hc hG (by omega) hn
  have h₂:=ih hP (by omega)
  have h₃:=aia hG.ne_zero hP
  have h₄:(∑i,tLm (pin i) (msg i) (G*P)) ≤
    (∑i,tLm (pin i) (msg i) G)+(∑i,tLm (pin i) (msg i) P):=by
   rw[←sum_add_distrib]
   refine sum_le_sum fun i _=> ?_
   have:=dPW hG.ne_zero hP (pin i) (msg i) 1
   have:=dPW hG.ne_zero hP (pin i) (msg i) 2
   unfold tLm
   omega
  have h₅:(∑i,tLn (pin i) (msg i) (G*P)) ≤
    (∑i,tLn (pin i) (msg i) G)+(∑i,tLn (pin i) (msg i) P):=by
   rw[←sum_add_distrib]
   refine sum_le_sum fun i _=> ?_
   have:=dPW hG.ne_zero hP (pin i) (msg i) 1
   have:=dPW hG.ne_zero hP (pin i) (msg i) 2
   unfold tLn
   omega
  exact tLg.tLK hu h₁ h₂ h₃ h₄ h₅
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
namespace tLg
def d0m(a b i m t:ℕ):=m≤2*t+i+a∧m≤t+i+b
variable{a b:ℕ}
theorem tLo{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hp:P≠0)(hc:Fintype.card ι=262144)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    d0m a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  12*(∑i,μ i)≤(∑i,tLm (pin i) (msg i) P)+262144*(6*a+6*b):=by
 have hl (t:ι):12*μ t≤tLm (pin t) (msg t) P+(6*a+6*b):=by
  obtain⟨i,hi,he⟩:=c5L hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=c5L hp (pin t) (msg t) 1
  have h₁:=(ht t i hi).1
  have h₂:=(ht t j hj).2
  unfold tLm
  omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 omega
theorem tLp{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  (hp:P≠0)(hc:Fintype.card ι=262144)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    d0m a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  12*(∑i,μ i)≤(∑i,tLn (pin i) (msg i) P)+262144*(9*a+3*b):=by
 have hl (t:ι):12*μ t≤tLn (pin t) (msg t) P+(9*a+3*b):=by
  obtain⟨i,hi,he⟩:=c5L hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=c5L hp (pin t) (msg t) 1
  have h₁:=(ht t i hi).1
  have h₂:=(ht t j hj).2
  unfold tLn
  omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 omega
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
include K₂ in
theorem tLh{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{s:ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hd:P.natDegree≤9)(hw:top P (9*131071+s))
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    d0m 0 2 i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  100*(∑i,μ i)≤832*262144+175*s:=by
 have hl:=tLo hp hc ht
 have hr:=tLp hp hc ht
 have hz:=tLM K₂ hi hc hp (by omega) hn
 exact tLj hd hz (fEC.mpr hw) (by omega) (by omega)
include K₂ in
theorem lHD{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{s:ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hd:P.natDegree≤5)(hw:top P (7*131071+s))(hs:s≤124290)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    d0m 1 3 i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  6*(∑i,μ i)≤12*262144+63*131071+539897+9*s:=by
 have hl:=tLo hp hc ht
 have hr:=tLp hp hc ht
 have hz:=tLM K₂ hi hc hp (by omega) hn
 exact tLi hd hz (fEC.mpr hw) hs (by omega) (by omega)
end tLg
end ce2.ce0
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z:ℕ}
variable{P:Biv k}{H:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
abbrev Col:=ℕ×ℕ×ℕ
def kcB:Finset Col:={(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),
  (0,1,0),(1,1,0),(2,1,0),(0,0,1),(1,0,1),(0,2,0)}
def col(x:Shape):Col:=(x 1,x 2,x 3)
def g(j:Col):=j.1+j.2.1+j.2.2
def r(j:Col):=j.2.1+2*j.2.2
def cap(j:Col):=if g j≤2 then 11 else 9
variable{j:Col}{x:Shape}
theorem inside(hw:ord x≤4):col x∈kcB:=by
 rw[ad8] at hw
 simp only[kcB,col,mem_insert,mem_singleton,Prod.mk.injEq]
 omega
theorem stats(hj:j∈kcB):r j≤4∧g j+r j≤4:=by
 have h₁:∀j∈kcB,r j≤4∧g j+r j≤4:=by decide+kernel
 exact h₁ j hj
structure Box(H:ahI k):Prop where
 tag:∀x∈H.support,col x∈kcB
 len:∀x∈H.support,x.degree≤cap (col x)
theorem tQl(hb:H.totalDegree≤11)(hu:Raw.index H=4)
  (hh:∀x∈H.support,10≤x.degree→x 1+x 2+x 3≤2):Box H:=by
 constructor
 · intro x hx
   have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   exact inside (hw.trans_eq hu)
 intro x hx
 have ht:x.degree≤11:=(le_totalDegree hx).trans hb
 specialize hh x hx
 unfold cap g col
 split<;>simp only at *<;>omega
def part(H:ahI k)(j:Col):Biv k:=
 ∑x∈H.support with col x=j,Polynomial.monomial (x 0) (H.coeff x)
def tMq(i:ℕ)(j:Col):=vec i j.1 j.2.1 j.2.2
theorem agB(x:Shape):tMq (x 0) (col x)=x:=by
 ext i
 fin_cases i<;>rfl
theorem tMn(i:ℕ)(H:ahI k)(j:Col):
  (part H j).coeff i=H.coeff (tMq i j):=by
 rw[part,Polynomial.finsetSum_coeff,sum_eq_single (tMq i j)]
 · rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_pos (show tMq i j 0=i from rfl)]
 · intro x hx hn
   rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg]
   intro hh
   apply hn
   conv=>lhs;rw[←agB x]
   rw[hh,(mem_filter.mp hx).2]
 · intro hn
   have he:tMq i j∉H.support:=fun h=>hn (mem_filter.mpr ⟨h,rfl⟩)
   rw[notMem_support_iff.mp he,map_zero,Polynomial.coeff_zero]
theorem tMr(i:ℕ)(j:Col):(tMq i j).degree=i+g j:=by
 rw[adW]
 change i+j.1+j.2.1+j.2.2=i+g j
 unfold g;omega
theorem tKS(hb:Box H)(j:Col):(part H j).natDegree≤cap j-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[tMn]
 by_contra hn
 have he:=hb.len _ (mem_support_iff.mpr hn)
 rw[tMr] at he
 change i+g j≤cap j at he
 omega
variable{B:ℕ}
theorem tKR(hb:H.totalDegree=B)(j:Col):
  (part H j).natDegree≤B-g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[tMn]
 by_contra hn
 have he:(tMq i j).degree≤B:=(le_totalDegree (mem_support_iff.mpr hn)).trans_eq hb
 rw[tMr] at he
 omega
theorem tKT(ht:Raw.altitude 131071 H=131071*B+m)(j:Col):
  top (part H j) (131071*(B-g j)+m):=by
 intro i hi
 rw[tMn] at hi ⊢
 have h:=(Raw.aFw.mp ht.le) _ (mem_support_iff.mpr hi)
 rw[tMr] at h
 omega
def base(j:Col):Shape:=vec j.1 j.2.1 j.2.2 0
def fac(k:Type)[Field k](j:Col):Polynomial k:=
 (-2:Polynomial k)^j.2.1*6^j.2.2
theorem tQN(x:Shape)(p:Polynomial k)(α β:k):
  aHn α β (monomial x p) =
   Polynomial.aeval (cc (Polynomial.C β)+aGe α) (Polynomial.monomial (x 0) p) *
   cc (fac k (col x))*monomial (base (col x)) 1:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,aHo,map_prod]
 simp_rw [map_pow,aHp]
 rw[Polynomial.aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp only[Fin.prod_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
  fac,col,map_mul,map_pow,map_neg,map_ofNat,map_one]
 change cc p*((cc (Polynomial.C β)+aGe α)^x 0*(xx 0^x 1 *
   ((-2*xx 1)^x 2*((6*xx 2)^x 3*1)))) =
  cc p*(cc (Polynomial.C β)+aGe α)^x 0*((-2)^x 2*6^x 3) *
   (1*(xx 0^x 1*(xx 1^x 2*(xx 2^x 3*(xx 3^0*1)))))
 simp only[mul_pow,pow_zero];ring
def aef(H:ahI k)(β:k)(j:Col):=
 Polynomial.taylor (Polynomial.C β) (part H j)
theorem tRA(hb:Box H)(α β:k):
  aHn α β H= ∑j∈kcB,
   Polynomial.aeval (aGe α) (aef H β j)*cc (fac k j)*monomial (base j) 1:=by
 conv=>lhs;rw[H.as_sum,map_sum,←sum_fiberwise_of_maps_to hb.tag]
 refine sum_congr rfl fun j hj=> ?_
 rw[aef,Polynomial.taylor_apply,Polynomial.aeval_comp,map_add,Polynomial.aeval_X,
  Polynomial.aeval_C,algebraMap_eq,add_comm,part,map_sum,sum_mul,sum_mul]
 refine sum_congr rfl fun x hx=> ?_
 rw[tQN,(mem_filter.mp hx).2]
def aI5(α:k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval fun i:Fin 4=>aGg α^i.val*xx i
theorem tRv(α:k)(i:Fin 4):aI5 α (xx i)=aGg α^i.val*xx i:=aeval_X _ _
theorem tRx(α:k)(x:Shape)(p:Polynomial k):
  aI5 α (monomial x p)=monomial x (aGn α^(ord x)*p):=by
 have he: ∑i:Fin 4,i.val*x i=ord x:=by rw[ad8];simp[Fin.sum_univ_succ];ring
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (aI5 α),tRv,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,aGg,map_pow]
 ring
theorem tRw(α:k)(F:ahI k)(x:Shape):
  (aI5 α F).coeff x=aGn α^(ord x)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [tRx,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
def tRC(k:Type)[Field k]:ahI k:=MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3
def face(k:Type)[Field k](j:Col)(i:ℕ):ahI k:=
 monomial (base j) 1*tRC k^i
theorem tQP(α:k):aGe α=aGg α*aI5 α (tRC k):=by
 simp only[tRC,aGe,map_add,tRv,Fin.val_zero,Fin.val_one,Fin.val_ofNat]
 change _=aGg α*(aGg α^0*xx 0+aGg α^1*xx 1+aGg α^2*xx 2+aGg α^3*xx 3)
 ring
theorem tQL(j:Col)(α:k):
  aI5 α (monomial (base j) 1)=aGg α^(r j)*monomial (base j) 1:=by
 have he:ord (base j)=r j:=by
  rw[ad8]
  change j.2.1+2*j.2.2+3*0=r j
  unfold r;omega
 rw[tRx,he,aGg,←map_pow,C_mul_monomial]
def input(H:ahI k)(α β:k)(j:Col)(i:ℕ):Polynomial k:=
 (aGn α)^(4+i-r j)*fac k j*(aef H β j).coeff i
def mUD(H:ahI k)(α β:k)(j:Col):ahI k:=
 ∑i∈range ((aef H β j).natDegree+1),cc (input H α β j i)*face k j i
theorem rotate{a b c d e f g h:ahI k}(he:a*d=g*h):
  a*b*c*(d*e*f)=g*(c*(h*f)*b*e):=by
 calc
  _=a*d*(b*c*e*f):=by ring
  _=_:=by rw[he];ring
theorem tQO(hj:j∈kcB)(H:ahI k)(α β:k):
  aI5 α (mUD H α β j)=aGg α^4 *
   (Polynomial.aeval (aGe α) (aef H β j)*cc (fac k j)*monomial (base j) 1):=by
 rw[mUD,map_sum,Polynomial.aeval_eq_sum_range,sum_mul,sum_mul,mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[input,face,map_mul,algHom_C,algebraMap_eq,map_mul (aI5 α),tQL,map_pow (aI5 α),
  map_mul,map_mul,map_pow,Algebra.smul_def,algebraMap_eq,tQP,mul_pow (aGg α) (aI5 α (tRC k))]
 have hh:=(stats hj).1
 have he:aGg α^(4+i-r j)*aGg α^r j=aGg α^4*aGg α^i:=by
  rw[←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
 change aGg α^(4+i-r j)*cc (fac k j)*cc ((aef H β j).coeff i) *
   (aGg α^r j*monomial (base j) 1*(aI5 α (tRC k))^i)=_
 exact rotate he
theorem r7w(k:Type)[Field k](j:Col)(i:ℕ):
  (face k j i).IsHomogeneous (g j+i):=by
 have h₀:(tRC k).IsHomogeneous 1:=
  (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
 have h₁:(monomial (base j) 1:ahI k).IsHomogeneous (g j):=by
  apply isHomogeneous_monomial
  rw[adW]
  change j.1+j.2.1+j.2.2+0=g j
  rfl
 exact h₁.mul (by simpa using h₀.pow i)
def sig(H:ahI k)(α β:k)(n:ℕ)(j:Col):=
 if g j≤n then input H α β j (n-g j) else 0
theorem tQM(H:ahI k)(α β:k)(j:Col)(hn:x.degree=n):
  (mUD H α β j).coeff x=sig H α β n j*(face k j (n-g j)).coeff x:=by
 rw[mUD,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_C_mul]
 by_cases he:g j≤n
 · rw[sig,if_pos he,sum_eq_single (n-g j)]
   · intro i hi hne
     rw[(r7w k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
   intro hi
   rw[mem_range] at hi
   rw[input,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:(aef H β j).natDegree<n-g j),mul_zero,zero_mul]
 rw[sig,if_neg he,zero_mul]
 refine sum_eq_zero fun i hi=> ?_
 rw[(r7w k j i).coeff_eq_zero (by omega:x.degree≠g j+i),mul_zero]
theorem tRu(hb:Box H)(hp:aGg α^m∣aHn α β H)
  (hn:x.degree=n)(hw:q+ord x≤4+m):
  aGn α^q∣ ∑j∈kcB,sig H α β n j*(face k j (n-g j)).coeff x:=by
 have ht:aI5 α (∑j∈kcB,mUD H α β j)=aGg α^4*aHn α β H:=by
  rw[tRA hb,map_sum,mul_sum]
  exact sum_congr rfl fun j hj=>tQO hj H α β
 obtain⟨F,hF⟩:=hp
 rw[hF,←mul_assoc,←pow_add,aGg,←map_pow] at ht
 have he:=congrArg (fun G:ahI k=>G.coeff x) ht
 simp only[tRw,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,tQM H α β _ hn] at he
 have hh:=dvd_mul_of_dvd_left (pow_dvd_pow (aGn α) hw) (F.coeff x)
 rw[←he,add_comm q,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh
def tRB(j:Col):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,a,b,c,d=>if j=(a,b,c)∧d=0 then 1 else 0
 | i+1,a,b,c,d=>
  (if a=0 then 0 else tRB j i (a-1) b c d) +
  (if b=0 then 0 else tRB j i a (b-1) c d) +
  (if c=0 then 0 else tRB j i a b (c-1) d) +
  (if d=0 then 0 else tRB j i a b c (d-1))
theorem way(k:Type)[Field k](j:Col)(i a b c d:ℕ):
  (face k j i).coeff (vec a b c d)=(tRB j i a b c d:Polynomial k):=by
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
  simp only[face,pow_zero,mul_one,MvPolynomial.coeff_monomial,hh,tRB]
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
  rw[hh,tRB]
  simp only[mul_add,MvPolynomial.coeff_add,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,ha,hb,hc,hd,
   show vec a b c d 0=a from rfl,show vec a b c d 1=b from rfl,show vec a b c d 2=c from rfl,
   show vec a b c d 3=d from rfl,ih,ite_not,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero]
def num(n:ℕ)(x j:Col):=
 tRB j (n-g j) (n-g x) x.1 x.2.1 x.2.2
abbrev tMO:=List (ℤ×Col)
def total(n:ℕ)(j:Col):tMO→ℤ
 | []=>0
 | (p,x)::L=>p*(num n x j:ℤ)+total n j L
def good(n m e:ℕ)(x:Col):=
 g x≤n∧n+e+g x+r x≤4+m
instance (n m e:ℕ) (x:Col):Decidable (good n m e x):=by unfold good;infer_instance
theorem tQQ{x:Col}{e:ℕ}(hb:Box H)(hp:aGg α^m∣aHn α β H)(hx:good n m e x):
  aGn α^(n+e)∣ ∑j∈kcB,(num n x j:Polynomial k)*sig H α β n j:=by
 have h₀:(tMq (n-g x) x).degree=n:=by rw[tMr,Nat.sub_add_cancel hx.1]
 have h₁:n+e+ord (tMq (n-g x) x)≤4+m:=by
  rw[ad8]
  change n+e+(x.1+2*x.2.1+3*x.2.2)≤4+m
  have hh:=hx.2
  unfold g r at hh
  omega
 have hh:=tRu hb hp h₀ h₁
 simp only[tMq,way] at hh
 simp only[num,mul_comm _ (sig H α β n _)]
 exact hh
theorem tMQ{L:tMO}{e:ℕ}(hb:Box H)(hp:aGg α^m∣aHn α β H)
  (hx:∀p∈L,good n m e p.2):
  aGn α^(n+e)∣ ∑j∈kcB,(total n j L:Polynomial k)*sig H α β n j:=by
 induction L with
 | nil=>simp[total]
 | cons p L ih=>
  rcases p with ⟨p,x⟩
  have h₀:good n m e x:=hx (p,x) (by simp)
  specialize ih (fun i hi=>hx i (List.mem_cons_of_mem _ hi))
  have h₁:=dvd_add (dvd_mul_of_dvd_right (tQQ hb hp h₀) (p:Polynomial k)) ih
  simpa only[total,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
   sum_add_distrib,←mul_sum] using h₁
variable{e:ℕ}{A:Finset Col}{L:tMO}
def akE(A:Finset Col)(n e:ℕ)(j:Col):=
 g j≤n∧n≤cap j∧j∉A∧4<g j+r j+e
instance (A:Finset Col) (n e:ℕ) (j:Col):Decidable (akE A n e j):=
 by unfold akE;infer_instance
def ticket(A:Finset Col)(j:Col)(n m e u:ℕ)(L:tMO):=
 j∈kcB∧g j≤n∧g j+r j=4∧(u=1∨u=2) ∧
  (∀p∈L,good n m e p.2)∧(∀x∈kcB,akE A n e x →
   total n x L=if x=j then (u:ℤ) else 0)
instance (A:Finset Col) (j:Col) (n m e u:ℕ) (L:tMO):Decidable (ticket A j n m e u L):=
 by unfold ticket;infer_instance
theorem skipped(hb:Box H)(ha:∀x∈A,part H x=0)
  (hc:j∈kcB)(hj:¬akE A n e j)(α β:k):aGn α^(n+e)∣sig H α β n j:=by
 unfold sig
 split
 case isFalse=>exact dvd_zero _
 case isTrue h=>
  unfold input
  by_cases h₁:j∈A
  · rw[aef,ha _ h₁,map_zero,Polynomial.coeff_zero,mul_zero]
    exact dvd_zero _
  by_cases h₂:cap j<n
  · have he:(aef H β j).natDegree<n-g j:=by
     have hh:g j≤cap j:=by have:=(stats hc).2;unfold cap;split<;>omega
     rw[aef,Polynomial.natDegree_taylor];have:=tKS hb j;omega
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
    exact dvd_zero _
  have hl:g j+r j+e≤4:=le_of_not_gt fun h₃=>hj ⟨h,by omega,h₁,h₃⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
theorem khH(hb:Box H)(ha:∀x∈A,part H x=0)
  (hp:aGg α^m∣aHn α β H)(ht:ticket A j n m e u L):
  aGn α^(n+e)∣(u:Polynomial k)*sig H α β n j:=by
 obtain⟨hj,_,_,_,hx,hy⟩:=ht
 have hh:=tMQ hb hp hx
 have he:aGn α^(n+e)∣ ∑x∈kcB,
   (((total n x L:Polynomial k)-(if x=j then (u:Polynomial k) else 0))*sig H α β n x):=by
  refine Finset.dvd_sum fun x hx'=> ?_
  by_cases h:akE A n e x
  · rw[hy x hx' h]
    split<;>simp
  exact dvd_mul_of_dvd_right (skipped hb ha hx' h _ _) _
 simp only[sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',if_pos hj] at he
 simpa only[sub_sub_cancel] using dvd_sub hh he
variable[CharP k 2130706433]
theorem f45(k:Type)[Field k][CharP k 2130706433](u:ℕ)(hu:0<u)(hs:u<2130706433):
  IsUnit (u:Polynomial k):=by
 have he:(u:k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 u).not.mpr (Nat.not_dvd_of_pos_of_lt hu hs)
 simpa only[map_natCast] using (isUnit_iff_ne_zero.mpr he).map (Polynomial.C:k →+* Polynomial k)
theorem extract(hb:Box H)(ha:∀x∈A,part H x=0)(hp:aGg α^m∣aHn α β H)
  (ht:ticket A j n m e u L):
  aGn α^e∣(aef H β j).coeff (n-g j):=by
 have hh:=khH hb ha hp ht
 obtain⟨hj,hg,hr,hu,_⟩:=ht
 have hv:IsUnit ((u:Polynomial k)*fac k j):=by
  refine(f45 k u (by omega) (by omega)).mul ?_
  have h₀:IsUnit (2:Polynomial k):=by simpa using f45 k 2 Dp Dp
  have h₁:IsUnit (6:Polynomial k):=by simpa using f45 k 6 Dp Dp
  exact(h₀.neg.pow _).mul (h₁.pow _)
 rw[sig,if_pos hg,input,show 4+(n-g j)-r j=n by omega,pow_add,
  show ∀a b c d:Polynomial k,a*(b*c*d)=a*c*(b*d) by intros;ring] at hh
 have hm:=(hv.dvd_mul_left).mp hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hm
def aTa(a b i m t:ℕ):=m≤2*t+i+a∧m≤t+i+b
def tMU(a b i m t:ℕ):=aTa a b i m t ∧
  (m=8→i+a≠6→m+1≤2*t+i+a)∧(m=9→i+a≠7→m+1≤2*t+i+a)
theorem tRy(hb:Box H)(ha:∀x∈A,part H x=0)(hp:aGg α^m∣aHn α β H)
  {b:ℕ}(ht:ticket A j n b e u L)
  (hn:(aef H β j).coeff (n-g j)≠0):
  b≤m→e≤Polynomial.rootMultiplicity α ((aef H β j).coeff (n-g j)):=
 fun hh=>(Polynomial.le_rootMultiplicity_iff hn).mpr (extract hb ha ((pow_dvd_pow _ hh).trans hp) ht)
theorem tRz(hb:Box H)(ha:∀x∈A,part H x=0)(hp:aGg α^m∣aHn α β H)
  {b:ℕ}(ht:ticket A j n b e u L)(he:5≤e)
  (hn:(aef H β j).coeff (n-g j)≠0):
  b≤m→e+(m-b)≤Polynomial.rootMultiplicity α ((aef H β j).coeff (n-g j)):=by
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
  unfold akE at hl ⊢
  exact⟨hl.1,hl.2.1,hl.2.2.1,by omega⟩
 exact tRy hb ha hp ht' hn le_rfl
theorem tQ1(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 0≠0):
  aTa 0 2 0 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 0):=
  tRy (j:=(1,0,1)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 0):=
  tRy (j:=(1,0,1)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 0):=
  tRy (j:=(1,0,1)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 0):=
  tRy (j:=(1,0,1)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 0):=
  tRz (j:=(1,0,1)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(1,(0,1,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ2(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 1≠0):
  aTa 0 2 1 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 1):=
  tRy (j:=(1,0,1)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 1):=
  tRy (j:=(1,0,1)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(2,0,0)),(2,(0,1,0)),(-1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 1):=
  tRy (j:=(1,0,1)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(2,(0,1,0)),(-2,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 1):=
  tRy (j:=(1,0,1)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 1):=
  tRz (j:=(1,0,1)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ3(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 2≠0):
  aTa 0 2 2 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 2):=
  tRy (j:=(1,0,1)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 2):=
  tRy (j:=(1,0,1)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(3,(0,1,0)),(2,(2,0,0)),(-2,(0,0,1)),(-1,(3,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 2):=
  tRy (j:=(1,0,1)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 2):=
  tRy (j:=(1,0,1)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 2):=
  tRz (j:=(1,0,1)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ4(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 3≠0):
  aTa 0 2 3 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 3):=
  tRy (j:=(1,0,1)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 3):=
  tRy (j:=(1,0,1)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(1,(0,0,0)),(4,(0,1,0)),(-2,(0,0,1)),(3,(2,0,0)),(-1,(3,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 3):=
  tRy (j:=(1,0,1)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 3):=
  tRy (j:=(1,0,1)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 3):=
  tRz (j:=(1,0,1)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ5(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 4≠0):
  aTa 0 2 4 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 4):=
  tRy (j:=(1,0,1)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 4):=
  tRy (j:=(1,0,1)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(4,(0,0,0)),(5,(0,1,0)),(-2,(0,0,1)),(4,(2,0,0)),(-1,(3,0,0)),(-6,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 4):=
  tRy (j:=(1,0,1)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 4):=
  tRy (j:=(1,0,1)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 4):=
  tRz (j:=(1,0,1)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(5,(0,1,0)),(-5,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ6(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 5≠0):
  aTa 0 2 5 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 5):=
  tRy (j:=(1,0,1)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 5):=
  tRy (j:=(1,0,1)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(10,(0,0,0)),(6,(0,1,0)),(-2,(0,0,1)),(5,(2,0,0)),(-1,(3,0,0)),(-10,(1,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 5):=
  tRy (j:=(1,0,1)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 5):=
  tRy (j:=(1,0,1)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 5):=
  tRz (j:=(1,0,1)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(6,(0,1,0)),(-6,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ7(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 6≠0):
  aTa 0 2 6 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 6):=
  tRy (j:=(1,0,1)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 6):=
  tRy (j:=(1,0,1)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(20,(0,0,0)),(7,(0,1,0)),(-2,(0,0,1)),(6,(2,0,0)),(-1,(3,0,0)),(-15,(1,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 6):=
  tRy (j:=(1,0,1)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 6):=
  tRy (j:=(1,0,1)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 6):=
  tRz (j:=(1,0,1)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(7,(0,1,0)),(-7,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ8(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 7≠0):
  aTa 0 2 7 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 7):=
  tRy (j:=(1,0,1)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(0,1,0)),(-5,(0,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 7):=
  tRy (j:=(1,0,1)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(35,(0,0,0)),(8,(0,1,0)),(-2,(0,0,1)),(7,(2,0,0)),(-1,(3,0,0)),(-21,(1,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 7):=
  tRy (j:=(1,0,1)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(1,(1,0,1)),(8,(0,1,0)),(-8,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 7):=
  tRy (j:=(1,0,1)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(1,(1,0,1)),(8,(0,1,0)),(-8,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 7):=
  tRz (j:=(1,0,1)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(8,(0,1,0)),(-8,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ9(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 8≠0):
  aTa 0 2 8 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 8):=
  tRy (j:=(1,0,1)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 8):=
  tRy (j:=(1,0,1)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(8,(1,0,0)),(9,(0,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 8):=
  tRy (j:=(1,0,1)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(-44,(0,0,0)),(9,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 8):=
  tRy (j:=(1,0,1)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(-36,(0,0,0)),(9,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 8):=
  tRz (j:=(1,0,1)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(9,(0,1,0)),(-9,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tRa(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (1,0,1)).coeff 9≠0):
  aTa 0 2 9 m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 9)):=by
 have h10:10≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 9):=
  tRy (j:=(1,0,1)) (n:=11) (b:=10) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 9):=
  tRy (j:=(1,0,1)) (n:=11) (b:=12) (e:=2) (u:=1) (L:=[(-1,(1,1,0)),(9,(1,0,0)),(10,(0,1,0))]) hb ha hp Kq hn
 have h14:14≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 9):=
  tRy (j:=(1,0,1)) (n:=11) (b:=14) (e:=3) (u:=1) (L:=[(-54,(0,0,0)),(10,(0,1,0)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h15:15≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 9):=
  tRy (j:=(1,0,1)) (n:=11) (b:=15) (e:=4) (u:=1) (L:=[(-45,(0,0,0)),(10,(0,1,0)),(-1,(0,0,1)),(-1,(0,2,0))]) hb ha hp Kq hn
 have h16:16≤ m→5+(m-16)≤Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff 9):=
  tRz (j:=(1,0,1)) (n:=11) (b:=16) (e:=5) (u:=1) (L:=[(1,(1,0,1)),(10,(0,1,0)),(-10,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tKE(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(i:ℕ)(hn:(aef H β (1,0,1)).coeff i≠0):
  aTa 0 2 i m (Polynomial.rootMultiplicity α ((aef H β (1,0,1)).coeff i)):=by
 have he:i≤9:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[aef,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (1,0,1)).natDegree≤9 from tKS hb (1,0,1))
 interval_cases i
 · exact tQ1 hb ha hp hn
 · exact tQ2 hb ha hp hn
 · exact tQ3 hb ha hp hn
 · exact tQ4 hb ha hp hn
 · exact tQ5 hb ha hp hn
 · exact tQ6 hb ha hp hn
 · exact tQ7 hb ha hp hn
 · exact tQ8 hb ha hp hn
 · exact tQ9 hb ha hp hn
 · exact tRa hb ha hp hn
theorem tQR(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 0≠0):
  aTa 0 2 0 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 0)):=by
 have h1:1≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 0):=
  tRy (j:=(0,2,0)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h3:3≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 0):=
  tRy (j:=(0,2,0)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 0):=
  tRy (j:=(0,2,0)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 0):=
  tRy (j:=(0,2,0)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→5+(m-7)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 0):=
  tRz (j:=(0,2,0)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQS(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 1≠0):
  aTa 0 2 1 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 1)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 1):=
  tRy (j:=(0,2,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 1):=
  tRy (j:=(0,2,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(1,(3,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 1):=
  tRy (j:=(0,2,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 1):=
  tRy (j:=(0,2,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 1):=
  tRz (j:=(0,2,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQT(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 2≠0):
  aTa 0 2 2 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 2)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 2):=
  tRy (j:=(0,2,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 2):=
  tRy (j:=(0,2,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 2):=
  tRy (j:=(0,2,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 2):=
  tRy (j:=(0,2,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 2):=
  tRz (j:=(0,2,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQU(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 3≠0):
  aTa 0 2 3 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 3)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 3):=
  tRy (j:=(0,2,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(-2,(1,0,0)),(2,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 3):=
  tRy (j:=(0,2,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(3,(1,0,0)),(-2,(2,0,0)),(-2,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 3):=
  tRy (j:=(0,2,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 3):=
  tRy (j:=(0,2,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 3):=
  tRz (j:=(0,2,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQV(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 4≠0):
  aTa 0 2 4 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 4)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 4):=
  tRy (j:=(0,2,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(5,(0,0,0)),(-3,(1,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 4):=
  tRy (j:=(0,2,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-7,(0,0,0)),(6,(1,0,0)),(-1,(0,0,1)),(-3,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 4):=
  tRy (j:=(0,2,0)) (n:=6) (b:=9) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 4):=
  tRy (j:=(0,2,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 4):=
  tRz (j:=(0,2,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQW(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 5≠0):
  aTa 0 2 5 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 5)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 5):=
  tRy (j:=(0,2,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(9,(0,0,0)),(-4,(1,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 5):=
  tRy (j:=(0,2,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-16,(0,0,0)),(10,(1,0,0)),(-1,(0,0,1)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 5):=
  tRy (j:=(0,2,0)) (n:=7) (b:=10) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 5):=
  tRy (j:=(0,2,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 5):=
  tRz (j:=(0,2,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQX(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 6≠0):
  aTa 0 2 6 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 6)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 6):=
  tRy (j:=(0,2,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(14,(0,0,0)),(-5,(1,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 6):=
  tRy (j:=(0,2,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-30,(0,0,0)),(15,(1,0,0)),(-1,(0,0,1)),(-5,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 6):=
  tRy (j:=(0,2,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 6):=
  tRy (j:=(0,2,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 6):=
  tRz (j:=(0,2,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQY(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 7≠0):
  aTa 0 2 7 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 7)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 7):=
  tRy (j:=(0,2,0)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(2,0,0)),(20,(0,0,0)),(-6,(1,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 7):=
  tRy (j:=(0,2,0)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(1,(3,0,0)),(-50,(0,0,0)),(21,(1,0,0)),(-1,(0,0,1)),(-6,(2,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 7):=
  tRy (j:=(0,2,0)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 7):=
  tRy (j:=(0,2,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 7):=
  tRz (j:=(0,2,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQZ(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 8≠0):
  aTa 0 2 8 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 8)):=by
 have h9:9≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 8):=
  tRy (j:=(0,2,0)) (n:=10) (b:=9) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 8):=
  tRy (j:=(0,2,0)) (n:=10) (b:=11) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-8,(1,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 8):=
  tRy (j:=(0,2,0)) (n:=10) (b:=13) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 8):=
  tRy (j:=(0,2,0)) (n:=10) (b:=14) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h15:15≤ m→5+(m-15)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 8):=
  tRz (j:=(0,2,0)) (n:=10) (b:=15) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tQ0(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (0,2,0)).coeff 9≠0):
  aTa 0 2 9 m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 9)):=by
 have h10:10≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 9):=
  tRy (j:=(0,2,0)) (n:=11) (b:=10) (e:=1) (u:=1) (L:=[(1,(2,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 9):=
  tRy (j:=(0,2,0)) (n:=11) (b:=12) (e:=2) (u:=1) (L:=[(1,(2,0,0)),(-9,(1,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 9):=
  tRy (j:=(0,2,0)) (n:=11) (b:=14) (e:=3) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h15:15≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 9):=
  tRy (j:=(0,2,0)) (n:=11) (b:=15) (e:=4) (u:=1) (L:=[(1,(0,2,0)),(-1,(1,1,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h16:16≤ m→5+(m-16)≤Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff 9):=
  tRz (j:=(0,2,0)) (n:=11) (b:=16) (e:=5) (u:=1) (L:=[(1,(0,2,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tKD(hb:Box H)(ha:∀x∈(∅:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(i:ℕ)(hn:(aef H β (0,2,0)).coeff i≠0):
  aTa 0 2 i m (Polynomial.rootMultiplicity α ((aef H β (0,2,0)).coeff i)):=by
 have he:i≤9:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[aef,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (0,2,0)).natDegree≤9 from tKS hb (0,2,0))
 interval_cases i
 · exact tQR hb ha hp hn
 · exact tQS hb ha hp hn
 · exact tQT hb ha hp hn
 · exact tQU hb ha hp hn
 · exact tQV hb ha hp hn
 · exact tQW hb ha hp hn
 · exact tQX hb ha hp hn
 · exact tQY hb ha hp hn
 · exact tQZ hb ha hp hn
 · exact tQ0 hb ha hp hn
theorem tRb(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 0≠0):
  tMU 1 3 0 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 0):=
  tRy (j:=(2,1,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 0):=
  tRy (j:=(2,1,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(1,(1,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 0):=
  tRy (j:=(2,1,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 0):=
  tRy (j:=(2,1,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(3,0,0)),(-2,(0,1,0)),(1,(1,0,0)),(1,(0,0,1)),(1,(1,1,0)),(-2,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→5+(m-8)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 0):=
  tRz (j:=(2,1,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(1,(1,0,0)),(-1,(0,1,0)),(-2,(2,0,0)),(1,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRc(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 1≠0):
  tMU 1 3 1 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 1):=
  tRy (j:=(2,1,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 1):=
  tRy (j:=(2,1,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(2,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 1):=
  tRy (j:=(2,1,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-6,(0,1,0)),(3,(1,0,0)),(3,(0,0,1)),(2,(1,1,0)),(-4,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 1):=
  tRy (j:=(2,1,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 1):=
  tRz (j:=(2,1,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRd(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 2≠0):
  tMU 1 3 2 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 2):=
  tRy (j:=(2,1,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 2):=
  tRy (j:=(2,1,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-1,(0,0,0)),(3,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 2):=
  tRy (j:=(2,1,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-1,(0,0,0)),(6,(1,0,0)),(-8,(0,1,0)),(-5,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 2):=
  tRy (j:=(2,1,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 2):=
  tRz (j:=(2,1,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(6,(1,0,0)),(-6,(0,1,0)),(-6,(2,0,0)),(3,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRe(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 3≠0):
  tMU 1 3 3 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 3):=
  tRy (j:=(2,1,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-2,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 3):=
  tRy (j:=(2,1,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-3,(0,0,0)),(4,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 3):=
  tRy (j:=(2,1,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-4,(0,0,0)),(10,(1,0,0)),(-10,(0,1,0)),(-6,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 3):=
  tRy (j:=(2,1,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 3):=
  tRz (j:=(2,1,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(10,(1,0,0)),(-10,(0,1,0)),(-8,(2,0,0)),(4,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRf(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 4≠0):
  tMU 1 3 4 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 4):=
  tRy (j:=(2,1,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-3,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 4):=
  tRy (j:=(2,1,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-6,(0,0,0)),(5,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 4):=
  tRy (j:=(2,1,0)) (n:=7) (b:=9) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-10,(0,0,0)),(15,(1,0,0)),(-12,(0,1,0)),(-7,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 4):=
  tRy (j:=(2,1,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 4):=
  tRz (j:=(2,1,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(15,(1,0,0)),(-15,(0,1,0)),(-10,(2,0,0)),(5,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRg(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 5≠0):
  tMU 1 3 5 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 5)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 5):=
  tRy (j:=(2,1,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-4,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 5):=
  tRy (j:=(2,1,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-10,(0,0,0)),(6,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 5):=
  tRy (j:=(2,1,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-20,(0,0,0)),(21,(1,0,0)),(-14,(0,1,0)),(-8,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 5):=
  tRy (j:=(2,1,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 5):=
  tRz (j:=(2,1,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(21,(1,0,0)),(-21,(0,1,0)),(-12,(2,0,0)),(6,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRh(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (2,1,0)).coeff 6≠0):
  tMU 1 3 6 m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 6)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 6):=
  tRy (j:=(2,1,0)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(1,0,0)),(-5,(0,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 6):=
  tRy (j:=(2,1,0)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(-1,(2,0,0)),(-15,(0,0,0)),(7,(1,0,0)),(-2,(0,0,1))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 6):=
  tRy (j:=(2,1,0)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(1,(3,0,0)),(-35,(0,0,0)),(28,(1,0,0)),(-16,(0,1,0)),(-9,(2,0,0)),(3,(0,0,1)),(2,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 6):=
  tRy (j:=(2,1,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(-1,(2,1,0)),(28,(1,0,0)),(-28,(0,1,0)),(-14,(2,0,0)),(7,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff 6):=
  tRz (j:=(2,1,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(-1,(2,1,0)),(28,(1,0,0)),(-28,(0,1,0)),(-14,(2,0,0)),(7,(1,1,0)),(3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tKF(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(i:ℕ)(hn:(aef H β (2,1,0)).coeff i≠0):
  tMU 1 3 i m (Polynomial.rootMultiplicity α ((aef H β (2,1,0)).coeff i)):=by
 have he:i≤6:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[aef,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (2,1,0)).natDegree≤6 from tKS hb (2,1,0))
 interval_cases i
 · exact tRb hb ha hp hn
 · exact tRc hb ha hp hn
 · exact tRd hb ha hp hn
 · exact tRe hb ha hp hn
 · exact tRf hb ha hp hn
 · exact tRg hb ha hp hn
 · exact tRh hb ha hp hn
theorem tRi(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 0≠0):
  aTa 1 4 0 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0)):=by
 have h2:2≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h4:4≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=4) (e:=2) (u:=2) (L:=[(-2,(1,0,0)),(2,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=6) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(1,(0,0,0)),(-3,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(1,(0,0,0)),(-3,(1,0,0)),(3,(0,1,0)),(3,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRz (j:=(4,0,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(1,(0,0,0)),(-1,(1,0,0)),(1,(2,0,0)),(-1,(3,0,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tRj(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 1≠0):
  aTa 1 4 1 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=5) (e:=2) (u:=2) (L:=[(-3,(1,0,0)),(5,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=7) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(3,(0,0,0)),(-4,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(4,(0,0,0)),(-6,(1,0,0)),(4,(0,1,0)),(4,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRz (j:=(4,0,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(5,(0,0,0)),(-4,(1,0,0)),(3,(2,0,0)),(-2,(3,0,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tRk(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 2≠0):
  aTa 1 4 2 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=6) (e:=2) (u:=2) (L:=[(-4,(1,0,0)),(9,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(6,(0,0,0)),(-5,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(10,(0,0,0)),(-10,(1,0,0)),(5,(0,1,0)),(5,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRz (j:=(4,0,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(15,(0,0,0)),(-10,(1,0,0)),(6,(2,0,0)),(-3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tRl(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 3≠0):
  aTa 1 4 3 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=7) (e:=2) (u:=2) (L:=[(-5,(1,0,0)),(14,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=9) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(10,(0,0,0)),(-6,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(20,(0,0,0)),(-15,(1,0,0)),(6,(0,1,0)),(6,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRz (j:=(4,0,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(35,(0,0,0)),(-20,(1,0,0)),(10,(2,0,0)),(-4,(3,0,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tRm(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 4≠0):
  aTa 1 4 4 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=8) (e:=2) (u:=2) (L:=[(-6,(1,0,0)),(20,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=10) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(15,(0,0,0)),(-7,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(35,(0,0,0)),(-21,(1,0,0)),(7,(0,1,0)),(7,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRz (j:=(4,0,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(70,(0,0,0)),(-35,(1,0,0)),(15,(2,0,0)),(-5,(3,0,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tRn(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 5≠0):
  aTa 1 4 5 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=7) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=9) (e:=2) (u:=2) (L:=[(-7,(1,0,0)),(27,(0,0,0)),(1,(2,0,0))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=11) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(21,(0,0,0)),(-8,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(-1,(3,0,0)),(56,(0,0,0)),(-28,(1,0,0)),(8,(0,1,0)),(8,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRz (j:=(4,0,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(126,(0,0,0)),(-56,(1,0,0)),(21,(2,0,0)),(-6,(3,0,0))]) hb ha hp Kq Dp hn
 unfold aTa
 omega
theorem tKG(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(i:ℕ)(hn:(aef H β (4,0,0)).coeff i≠0):
  aTa 1 4 i m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff i)):=by
 have he:i≤5:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[aef,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (4,0,0)).natDegree≤5 from tKS hb (4,0,0))
 interval_cases i
 · exact tRi hb ha hp hn
 · exact tRj hb ha hp hn
 · exact tRk hb ha hp hn
 · exact tRl hb ha hp hn
 · exact tRm hb ha hp hn
 · exact tRn hb ha hp hn
theorem tRo(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 0≠0):
  tMU 2 4 0 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0)):=by
 have h3:3≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h5:5≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(1,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h7:7≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(1,(0,0,0)),(-3,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h8:8≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRy (j:=(4,0,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(2,(3,0,0)),(1,(0,0,0)),(-1,(2,0,0)),(-1,(0,0,1)),(1,(1,1,0)),(-1,(2,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→5+(m-9)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 0):=
  tRz (j:=(4,0,0)) (n:=4) (b:=9) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(1,(0,0,0)),(-1,(1,0,0)),(1,(2,0,0)),(-1,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRp(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 1≠0):
  tMU 2 4 1 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1)):=by
 have h4:4≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h6:6≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(2,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(3,(0,0,0)),(-4,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h9:9≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRy (j:=(4,0,0)) (n:=5) (b:=9) (e:=4) (u:=1) (L:=[(2,(3,0,0)),(4,(0,0,0)),(-2,(0,1,0)),(-2,(2,0,0)),(-1,(0,0,1)),(2,(1,1,0)),(-1,(2,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→5+(m-10)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 1):=
  tRz (j:=(4,0,0)) (n:=5) (b:=10) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(5,(0,0,0)),(-4,(1,0,0)),(3,(2,0,0)),(-2,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRq(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 2≠0):
  tMU 2 4 2 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2)):=by
 have h5:5≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h7:7≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(3,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h8:8≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(6,(0,0,0)),(-5,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h10:10≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRy (j:=(4,0,0)) (n:=6) (b:=10) (e:=4) (u:=1) (L:=[(2,(3,0,0)),(10,(0,0,0)),(-5,(0,1,0)),(-3,(2,0,0)),(-1,(0,0,1)),(3,(1,1,0)),(-1,(2,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→5+(m-11)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 2):=
  tRz (j:=(4,0,0)) (n:=6) (b:=11) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(15,(0,0,0)),(-10,(1,0,0)),(6,(2,0,0)),(-3,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRr(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 3≠0):
  tMU 2 4 3 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3)):=by
 have h6:6≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h8:8≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(4,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h9:9≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=9) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(10,(0,0,0)),(-6,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h11:11≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRy (j:=(4,0,0)) (n:=7) (b:=11) (e:=4) (u:=1) (L:=[(2,(3,0,0)),(20,(0,0,0)),(-9,(0,1,0)),(-4,(2,0,0)),(-1,(0,0,1)),(4,(1,1,0)),(-1,(2,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→5+(m-12)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 3):=
  tRz (j:=(4,0,0)) (n:=7) (b:=12) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(35,(0,0,0)),(-20,(1,0,0)),(10,(2,0,0)),(-4,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRs(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 4≠0):
  tMU 2 4 4 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4)):=by
 have h7:7≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h9:9≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=9) (e:=2) (u:=1) (L:=[(5,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h11:11≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=11) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(15,(0,0,0)),(-7,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h12:12≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRy (j:=(4,0,0)) (n:=8) (b:=12) (e:=4) (u:=1) (L:=[(2,(3,0,0)),(35,(0,0,0)),(-14,(0,1,0)),(-5,(2,0,0)),(-1,(0,0,1)),(5,(1,1,0)),(-1,(2,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→5+(m-13)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 4):=
  tRz (j:=(4,0,0)) (n:=8) (b:=13) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(70,(0,0,0)),(-35,(1,0,0)),(15,(2,0,0)),(-5,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tRt(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(hn:(aef H β (4,0,0)).coeff 5≠0):
  tMU 2 4 5 m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5)):=by
 have h8:8≤ m→1≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp Kq hn
 have h10:10≤ m→2≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=10) (e:=2) (u:=1) (L:=[(6,(0,0,0)),(-1,(0,0,1))]) hb ha hp Kq hn
 have h12:12≤ m→3≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=12) (e:=3) (u:=1) (L:=[(-1,(2,0,0)),(21,(0,0,0)),(-8,(0,1,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp Kq hn
 have h13:13≤ m→4≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRy (j:=(4,0,0)) (n:=9) (b:=13) (e:=4) (u:=1) (L:=[(2,(3,0,0)),(56,(0,0,0)),(-20,(0,1,0)),(-6,(2,0,0)),(-1,(0,0,1)),(6,(1,1,0)),(-1,(2,1,0))]) hb ha hp Kq hn
 have h14:14≤ m→5+(m-14)≤Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff 5):=
  tRz (j:=(4,0,0)) (n:=9) (b:=14) (e:=5) (u:=1) (L:=[(1,(4,0,0)),(126,(0,0,0)),(-56,(1,0,0)),(21,(2,0,0)),(-6,(3,0,0))]) hb ha hp Kq Dp hn
 unfold tMU aTa
 omega
theorem tMj(hb:Box H)(ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (hp:aGg α^m∣aHn α β H)(i:ℕ)(hn:(aef H β (4,0,0)).coeff i≠0):
  tMU 2 4 i m (Polynomial.rootMultiplicity α ((aef H β (4,0,0)).coeff i)):=by
 have he:i≤5:=by
  have h₀:=Polynomial.le_natDegree_of_ne_zero hn
  rw[aef,Polynomial.natDegree_taylor] at h₀
  exact h₀.trans (show(part H (4,0,0)).natDegree≤5 from tKS hb (4,0,0))
 interval_cases i
 · exact tRo hb ha hp hn
 · exact tRp hb ha hp hn
 · exact tRq hb ha hp hn
 · exact tRr hb ha hp hn
 · exact tRs hb ha hp hn
 · exact tRt hb ha hp hn
theorem tKH(hu:Raw.index H=4)(hb:Box H):
  part H (1,0,1)≠0∨part H (0,2,0)≠0∨part H (2,1,0)≠0∨part H (4,0,0)≠0:=by
 have hn:H≠0:=by intro he;rw[he,Raw.index,weightedTotalDegree] at hu;simp at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
 have hw:ord x=4:=he.symm.trans hu
 have hv:part H (col x)≠0:=by
  intro hz
  have hh:=tMn (x 0) H (col x)
  rw[hz,Polynomial.coeff_zero,agB] at hh
  exact mem_support_iff.mp hx hh.symm
 have hc:col x=(1,0,1)∨col x=(0,2,0)∨col x=(2,1,0)∨col x=(4,0,0):=by
  have h₀:=hb.tag x hx
  rw[ad8] at hw
  simp only[kcB,col,mem_insert,mem_singleton,Prod.mk.injEq] at h₀ ⊢
  omega
 rcases hc with h|h|h|h
 · exact Or.inl (h ▸ hv)
 · exact Or.inr (Or.inl (h ▸ hv))
 · exact Or.inr (Or.inr (Or.inl (h ▸ hv)))
 · exact Or.inr (Or.inr (Or.inr (h ▸ hv)))
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{s:ℕ}
include K₂ in
theorem tKM(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(ht:Raw.altitude 131071 H=131071*11+s)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H)
  (hz:part H (1,0,1)≠0∨part H (0,2,0)≠0):
  100*(∑i,μ i)≤832*262144+175*s:=by
 have ha:∀x∈(∅:Finset Col),part H x=0:=by simp
 rcases hz with h|h
 · exact tLg.tLh K₂ (s:=s) (μ:=μ) hi hc h (tKS hb (1,0,1))
    (tKT ht (1,0,1)) hn (fun t=>tKE hb ha (hp t))
 · exact tLg.tLh K₂ (s:=s) (μ:=μ) hi hc h (tKS hb (0,2,0))
    (tKT ht (0,2,0)) hn (fun t=>tKD hb ha (hp t))
theorem tKQ(hb:Box H)(hr:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2):
  (part H (2,1,0)).natDegree≤5:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[tMn]
 by_contra hn
 have hm:=mem_support_iff.mpr hn
 have ht:=hb.len _ hm
 have hx:=hr _ hm
 rw[tMr] at ht hx
 change i+3≤9 at ht
 change i+3=9→2+1+0≤2 at hx
 omega
include K₂ in
theorem tKN(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(hr:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2)
  (ht:Raw.altitude 131071 H=131071*10+s)(hs:s≤124290)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H)
  (ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)(hp3:part H (2,1,0)≠0):
  6*(∑i,μ i)≤12*262144+63*131071+539897+9*s:=by
 exact tLg.lHD K₂ (s:=s) (μ:=μ) hi hc hp3 (tKQ hb hr)
  (tKT ht (2,1,0)) hs hn (fun t i h=>(tKF hb ha (hp t) i h).1)
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
def tK6(α β:k)(G:Biv k):=81*level α β 2 G+79*level α β 1 G
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem tKY(hg:Irreducible G)(hd:G.natDegree=1)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tK6 α β G≤0+160*abe α β G f+0*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 omega
theorem tKZ(hg:Irreducible G)(hd:G.natDegree=2)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tK6 α β G≤160+2*abe α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   by_cases r1:1≤level α β 1 G
   · have hx:1≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tK0(hg:Irreducible G)(hd:G.natDegree=3)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  3*tK6 α β G≤802+164*abe α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tK1(hg:Irreducible G)(hd:G.natDegree=4)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tK6 α β G≤320+52*abe α β G f+27*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tK2(hg:Irreducible G)(hd:G.natDegree=5)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  3*tK6 α β G≤1130+6*abe α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,1,1,0,0,0]) (R:=[2,1,1,0,0,0,0,0,0]) (S:=[1,0,0,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tK3(hg:Irreducible G)(hd:G.natDegree=6)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tK6 α β G≤461+21*abe α β G f+20*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[2,2,1,1,0,0,0]) (R:=[3,2,2,1,1,0,0,0,0,0,0]) (S:=[1,1,0,0,0,0,1,0,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,0,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tK4(hg:Irreducible G)(hd:G.natDegree=7)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  13*tK6 α β G≤6722+0*abe α β G f+241*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,1,1,0,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,0,1,0,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem tK5(hg:Irreducible G)(hd:G.natDegree=8)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*tK6 α β G≤578+1*abe α β G f+16*rootMultiplicity α (res G G.natDegree):=by
 have hc:=fQZ hg (by omega) α β
 obtain⟨hs,ht⟩:=dbR hg.ne_zero α β
 have hp:=fRb (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold tK6
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[3,2,2,1,1,0,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,0,1,1,0,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      tLa (w:=[4,3,2,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   omega
 omega
end ce2.ce0
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.ce0
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem tKX(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0):
  (∑i,tK6 (pin i) (msg i) P)≤2802129*P.natDegree+241*weight P:=by
 have hh (i:ι):tK6 (pin i) (msg i) P ≤
   241*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=db3 ht (pin i) 1
  have h₂:=db3 ht (pin i) 2
  rw[hc] at h₁ h₂
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  unfold tK6
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 have:=total hi (leadingCoeff_ne_zero.mpr hp)
 have:=tK9 hp
 omega
variable(K':Type)[Field K'][Algebra (Polynomial k) K'][IsFractionRing (Polynomial k) K']
 [CharP K' 2130706433]
include K' in
theorem tK8(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:Irreducible G)(hu:G.natDegree≤8)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→tKr pin msg F):
  (∑i,tK6 (pin i) (msg i) G)≤2802129*G.natDegree+241*weight G:=by
 by_cases hz:G.natDegree=0
 · exact tKX hi hg.ne_zero hz
 have hd:0<G.natDegree:=by omega
 have hv:=dWD K' hg hd (by omega)
 obtain⟨f,hf,ht,hm⟩:=hn G hg.ne_zero hd hu
 have h₁:=dZN hi hc hg.ne_zero hd hf ht hm
 have h₂:=(total hi hv).trans (tLb (fEC.mp le_rfl:top G (weight G)) hd (by omega)
  (degree_le hg.ne_zero))
 have h₃:=degree_le hg.ne_zero
 have cases:G.natDegree=1∨G.natDegree=2∨G.natDegree=3∨G.natDegree=4 ∨
   G.natDegree=5∨G.natDegree=6∨G.natDegree=7∨G.natDegree=8:=by omega
 rcases cases with h|h|h|h|h|h|h|h
 · have he:=sum_le_sum (s:=univ) fun i _=>tKY hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tKZ hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tK0 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tK1 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tK2 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tK3 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tK4 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>tK5 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
include K' in
theorem tK7(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤8)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→tKr pin msg F):
  (∑i,tK6 (pin i) (msg i) P)≤2802129*P.natDegree+241*weight P:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu'=>exact tKX hi hp (natDegree_eq_zero_of_isUnit hu')
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hu ⊢
  have h₁:=tK8 K' hi hc hG (by omega) hn
  have h₂:=ih hP (by omega)
  have h₃:=aia hG.ne_zero hP
  have h₄:(∑i,tK6 (pin i) (msg i) (G*P)) ≤
    (∑i,tK6 (pin i) (msg i) G)+(∑i,tK6 (pin i) (msg i) P):=by
   rw[←sum_add_distrib]
   refine sum_le_sum fun i _=> ?_
   have:=dPW hG.ne_zero hP (pin i) (msg i) 1
   have:=dPW hG.ne_zero hP (pin i) (msg i) 2
   unfold tK6
   omega
  omega
end ce2.ce0
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z:ℕ}
variable{P:Biv k}{H:ahI k}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
variable{j:Col}{A:Finset Col}{L:tMO}
variable[CharP k 2130706433]
variable{Q:Biv k}
def ae1(A:Finset Col)(n:ℕ)(L:tMO):=
 (∀p∈L,good n n 2 p.2)∧(∀x∈kcB,akE A n 2 x →
  total n x L=(if x=(4,0,0) then 2 else 0)-(if x=(2,1,0) then 1 else 0))
instance (A:Finset Col) (n:ℕ) (L:tMO):Decidable (ae1 A n L):=
 by unfold ae1;infer_instance
theorem tMo(hb:Box H)(ha:∀x∈A,part H x=0)
  (hp:aGg α^n∣aHn α β H)(ht:ae1 A n L)(hi:n=i+4):
  aGn α^2∣(aef H β (4,0,0)).coeff i+(aef H β (2,1,0)).coeff (i+1):=by
 have hh:=tMQ hb hp ht.1
 have he:aGn α^(n+2)∣ ∑x∈kcB,
   (((total n x L:Polynomial k)-(if x=(4,0,0) then (2:Polynomial k) else 0) +
    (if x=(2,1,0) then (1:Polynomial k) else 0))*sig H α β n x):=by
  refine Finset.dvd_sum fun x hx=> ?_
  by_cases h:akE A n 2 x
  · rw[ht.2 x hx h]
    split_ifs<;>norm_num
  exact dvd_mul_of_dvd_right (skipped hb ha hx h _ _) _
 have ha':(4,0,0)∈kcB:=by decide
 have hb':(2,1,0)∈kcB:=by decide
 simp only[add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul,zero_mul,one_mul,
  sum_ite_eq',if_pos ha',if_pos hb'] at he
 have hz:aGn α^(n+2)∣2*sig H α β n (4,0,0)-sig H α β n (2,1,0):=by
  have:=dvd_sub hh he
  rwa[sub_add_eq_sub_sub,sub_sub_cancel] at this
 have h₀:sig H α β n (4,0,0)=aGn α^n*(aef H β (4,0,0)).coeff i:=by
  simp only[sig,g,input,r,fac]
  rw[if_pos (by omega),show n-(4+0+0)=i by omega,show 4+i-(0+2*0)=n by omega]
  simp
 have h₁:sig H α β n (2,1,0)=aGn α^n*(-2)*(aef H β (2,1,0)).coeff (i+1):=by
  simp only[sig,g,input,r,fac]
  rw[if_pos (by omega),show n-(2+1+0)=i+1 by omega,show 4+(i+1)-(1+2*0)=n by omega]
  simp
 rw[h₀,h₁,pow_add,show ∀x y z:Polynomial k,2*(x*y)-x*(-2)*z=x*(2*(y+z)) by intros;ring] at hz
 have hv:=(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hz
 have hu:IsUnit (2:Polynomial k):=by simpa using f45 k 2 (by decide) (by decide)
 exact hu.dvd_mul_left.mp hv
def mixed(P Q:Biv k):=Polynomial.C (5:Polynomial k)*P+Polynomial.derivative Q
theorem tMR(P Q:Biv k)(i:ℕ):
  (mixed P Q).coeff i=5*P.coeff i+((i+1:ℕ):Polynomial k)*Q.coeff (i+1):=by
 rw[mixed,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_derivative,mul_comm (Q.coeff _),Nat.cast_add,Nat.cast_one]
theorem tMS(P Q:Biv k)(i:ℕ)(β:k):
  (Polynomial.taylor (Polynomial.C β) (mixed P Q)).coeff i =
   5*(Polynomial.taylor (Polynomial.C β) P).coeff i +
   ((i+1:ℕ):Polynomial k)*(Polynomial.taylor (Polynomial.C β) Q).coeff (i+1):=by
 rw[mixed,map_add,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_derivative]
 exact tMR _ _ _
theorem kuO(hp:P.natDegree≤5)(hq:Q.natDegree≤6):(mixed P Q).natDegree≤5:=by
 unfold mixed
 apply Polynomial.natDegree_add_le_of_degree_le
 · exact(Polynomial.natDegree_C_mul_le ..).trans hp
 have:=Polynomial.natDegree_derivative_le Q
 omega
theorem tMk(hp:P.natDegree≤5)(hq:Q.natDegree≤6)
  (ht:top P (786426+m))(hs:top Q (917497+m)):
  top (mixed P Q) (786426+m):=by
 intro i hi
 have hu:=(Polynomial.le_natDegree_of_ne_zero hi).trans (kuO hp hq)
 have h₁:(P.coeff i).natDegree+131071*i≤786426+m:=by
  by_cases he:P.coeff i=0
  · rw[he,Polynomial.natDegree_zero];omega
  exact ht i he
 have h₂:(Q.coeff (i+1)).natDegree+131071*i≤786426+m:=by
  by_cases he:Q.coeff (i+1)=0
  · rw[he,Polynomial.natDegree_zero];omega
  have:=hs (i+1) he
  omega
 rw[tMR]
 refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_add_le ..) _) ?_
 have h₃:=Polynomial.natDegree_mul_le (p:=(5:Polynomial k)) (q:=P.coeff i)
 have h₄:=Polynomial.natDegree_mul_le (p:=((i+1:ℕ):Polynomial k)) (q:=Q.coeff (i+1))
 rw[Polynomial.natDegree_natCast] at h₄
 rw[Polynomial.natDegree_ofNat] at h₃
 omega
theorem tMT(α:k)(f g z:Polynomial k)(hn:5*f+z*g≠0):
  (f≠0∧Polynomial.rootMultiplicity α f≤Polynomial.rootMultiplicity α (5*f+z*g)) ∨
  (g≠0∧Polynomial.rootMultiplicity α g≤Polynomial.rootMultiplicity α (5*f+z*g)):=by
 by_contra! h
 have h₁:(Polynomial.X-Polynomial.C α)^(Polynomial.rootMultiplicity α (5*f+z*g)+1)∣f:=by
  by_cases hf:f=0
  · rw[hf];exact dvd_zero _
  exact(pow_dvd_pow _ (h.1 hf)).trans (Polynomial.pow_rootMultiplicity_dvd f α)
 have h₂:(Polynomial.X-Polynomial.C α)^(Polynomial.rootMultiplicity α (5*f+z*g)+1)∣g:=by
  by_cases hg:g=0
  · rw[hg];exact dvd_zero _
  exact(pow_dvd_pow _ (h.2 hg)).trans (Polynomial.pow_rootMultiplicity_dvd g α)
 have:=(Polynomial.le_rootMultiplicity_iff hn).mpr
  (dvd_add (dvd_mul_of_dvd_right h₁ 5) (dvd_mul_of_dvd_right h₂ z))
 omega
def tMP(mode j:ℕ):ℕ:=
 if (mode=6∧j=9)∨(mode=7∧j=8) then 1 else 0
def aAN(mode a b i m t:ℕ):=
 m+tMP mode m≤2*t+i+a∧m≤t+i+b
theorem tMp{P Q:Biv k}
  (hp:∀i,(Polynomial.taylor (Polynomial.C β) P).coeff i≠0 →
   tMU 2 4 i m (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) P).coeff i)))
  (hq:∀i,(Polynomial.taylor (Polynomial.C β) Q).coeff i≠0 →
   tMU 1 3 i m (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) Q).coeff i)))
  (hv:m=8→(Polynomial.X-Polynomial.C α)^2 ∣
   (Polynomial.taylor (Polynomial.C β) P).coeff 4+(Polynomial.taylor (Polynomial.C β) Q).coeff 5)
  (i:ℕ)(hn:(Polynomial.taylor (Polynomial.C β) (mixed P Q)).coeff i≠0):
  aAN 7 2 4 i m (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (mixed P Q)).coeff i)):=by
 rw[tMS] at hn ⊢
 unfold aAN tMP
 by_cases h:m=8∧i=4
 · obtain⟨rfl,rfl⟩:=h
   have he:(Polynomial.X-Polynomial.C α)^2 ∣
     5*(Polynomial.taylor (Polynomial.C β) P).coeff 4+
     ((4+1:ℕ):Polynomial k)*(Polynomial.taylor (Polynomial.C β) Q).coeff (4+1):=by
    norm_num
    rw[←mul_add]
    exact dvd_mul_of_dvd_right (hv rfl) _
   have:=(Polynomial.le_rootMultiplicity_iff hn).mpr he
   split_ifs<;>omega
 rcases tMT α _ _ _ hn with ⟨hf,hf'⟩|⟨hg,hg'⟩
 · specialize hp i hf
   unfold tMU aTa at hp
   split_ifs<;>omega
 specialize hq (i+1) hg
 unfold tMU aTa at hq
 split_ifs<;>omega
theorem tMt{P Q:Biv k}
  (hz:mixed P Q=0)
  (hq:∀i,(Polynomial.taylor (Polynomial.C β) Q).coeff i≠0 →
   tMU 1 3 i m (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) Q).coeff i)))
  (hv:m=9→(Polynomial.X-Polynomial.C α)^2 ∣
   (Polynomial.taylor (Polynomial.C β) P).coeff 5+(Polynomial.taylor (Polynomial.C β) Q).coeff 6)
  (i:ℕ)(hn:(Polynomial.taylor (Polynomial.C β) Q).coeff i≠0):
  aAN 6 1 3 i m (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) Q).coeff i)):=by
 unfold aAN tMP
 by_cases h:m=9∧i=6
 · obtain⟨rfl,rfl⟩:=h
   have h₀:=tMS P Q 5 β
   rw[hz,map_zero,Polynomial.coeff_zero] at h₀
   have he:(Polynomial.X-Polynomial.C α)^2∣(Polynomial.taylor (Polynomial.C β) Q).coeff 6:=by
    have hh:(Polynomial.taylor (Polynomial.C β) Q).coeff 6 =
      -5*((Polynomial.taylor (Polynomial.C β) P).coeff 5+
        (Polynomial.taylor (Polynomial.C β) Q).coeff 6):=by
     norm_num at h₀
     linear_combination -h₀
    rw[hh]
    exact dvd_mul_of_dvd_right (hv rfl) _
   have:=(Polynomial.le_rootMultiplicity_iff hn).mpr he
   split_ifs<;>omega
 specialize hq i hn
 unfold tMU aTa at hq
 split_ifs<;>omega
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z B s:ℕ}
variable{P Q:Biv k}{H:ahI k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable[CharP k 2130706433]
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
def tMs(unit J mode y:ℕ):=unit*(J-y)-81*tMP mode y
theorem tKP{J unit p rate:ℕ}(hc:Fintype.card ι=262144)
  (h:unit*(∑t,μ t)+p≤unit*J*262144+rate*s):
  p≤(∑t,tMs unit J 0 (μ t))+rate*s:=by
 have hu (y:ℕ):unit*J≤unit*y+tMs unit J 0 y:=by
  simp only[tMs,tMP,if_neg (by omega:¬ (0=6∧y=9∨0=7∧y=8)),mul_zero,Nat.sub_zero]
  rw[←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)
 have hh:=sum_le_sum (s:=univ) fun t _=>hu (μ t)
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at hh
 rw[Nat.mul_comm 262144, ←Nat.mul_assoc] at hh
 omega
include K₂ in
theorem tMm{J mode:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤d)(hd:d≤8)(hw:top P (w+s))
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    aAN mode a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*J*262144≤(∑t,tMs 160 J mode (μ t))+
   2802129*d+241*w+262144*(81*a+79*b)+241*s:=by
 have hl (t:ι):160*J≤tMs 160 J mode (μ t)+tK6 (pin t) (msg t) P+(81*a+79*b):=by
  obtain⟨i,hi',he⟩:=c5L hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=c5L hp (pin t) (msg t) 1
  have h₁:=(ht t i hi').1
  have h₂:=(ht t j hj).2
  unfold tK6 tMs
  omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 have hx:=tK7 K₂ hi hc hp (hu.trans hd) (fun F h₁ h₂ h₃=>hn F h₁ h₂ (by omega))
 have hw':=ce0.fEC.mpr hw
 omega
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z B s:ℕ}
variable{P Q:Biv k}{H:ahI k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable[CharP k 2130706433]
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
theorem tKO(j:Col)(hs:aTw H≤n):
  (part H j).natDegree≤n-2*g j:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[tMn]
 by_contra hn
 have ht:Finsupp.weight slope (tMq i j)≤aTw H:=
  Finset.le_sup (f:=Finsupp.weight slope) (mem_support_iff.mpr hn)
 rw[aei,tMr] at ht
 change i+g j+g j≤aTw H at ht
 omega
theorem tMl(hp:P.natDegree≤5)(hq:Q.natDegree≤6)
  (hb:10≤B)(ht:top P (131071*(B-4)+s))(hs:top Q (131071*(B-3)+s)):
  top (mixed P Q) (131071*(B-4)+s):=by
 have hh:131071*(B-4)+s=786426+(131071*(B-10)+s):=by omega
 have hj:131071*(B-3)+s=917497+(131071*(B-10)+s):=by omega
 rw[hh] at ht ⊢
 rw[hj] at hs
 exact tMk hp hq ht hs
include K₂ in
theorem tKV(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤d)(hd:d≤8)(hw:top P (w+s))
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (ht:∀t i,(Polynomial.taylor (Polynomial.C (msg t)) P).coeff i≠0 →
    aTa a b i (μ t)
     (Polynomial.rootMultiplicity (pin t) ((Polynomial.taylor (Polynomial.C (msg t)) P).coeff i))):
  160*(∑t,μ t)≤2802129*d+241*w+262144*(81*a+79*b)+241*s:=by
 have hl (t:ι):160*μ t≤tK6 (pin t) (msg t) P+(81*a+79*b):=by
  obtain⟨i,hi',he⟩:=c5L hp (pin t) (msg t) 2
  obtain⟨j,hj,hf⟩:=c5L hp (pin t) (msg t) 1
  have h₁:=(ht t i hi').1
  have h₂:=(ht t j hj).2
  unfold tK6
  omega
 have h:=sum_le_sum (s:=univ) fun i _=>hl i
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h
 have hx:=tK7 K₂ hi hc hp (hu.trans hd) (fun F h₁ h₂ h₃=>hn F h₁ h₂ (by omega))
 have hw':=ce0.fEC.mpr hw
 omega
def tKW(μ:ι→ℕ)(s U J mode agx rate:ℕ):Prop:=
 agx≤(∑i,tMs U J mode (μ i))+rate*s
include K₂ in
theorem tKU(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(hB:10≤B)
  (ht:Raw.altitude 131071 H=131071*B+s)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H)
  (ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0)
  (h2:part H (2,1,0)≠0):
  tKW μ s 160 (B+4) 6 (160*(B+4)*262144-318*262144-6*2802129-241*(131071*(B-3))) 241 ∨
  tKW μ s 160 (B+4) 7 (160*(B+4)*262144-478*262144-5*2802129-241*(131071*(B-4))) 241:=by
 unfold tKW
 have hF:(part H (4,0,0)).natDegree≤5:=tKS hb (4,0,0)
 have hG:(part H (2,1,0)).natDegree≤6:=tKS hb (2,1,0)
 by_cases h3:mixed (part H (4,0,0)) (part H (2,1,0))=0
 · left
   have hm:=tMm K₂ (a:=1) (b:=3) (d:=6) (w:=131071*(B-3)) (s:=s)
    (J:=B+4) (mode:=6) (μ:=μ) hi hc h2 hG (by decide) (tKT ht (2,1,0)) hn (by
     intro j
     refine tMt h3 (tKF hb ha (hp j)) ?_
     intro he
     have hh:=hp j
     rw[he] at hh
     exact tMo (i:=5) (L:=[(27,(0,0,0)),(-7,(1,0,0)),(1,(2,0,0))])
      hb ha hh (by decide+kernel) rfl)
   omega
 right
 have hm:=tMm K₂ (a:=2) (b:=4) (d:=5) (w:=131071*(B-4)) (s:=s)
  (J:=B+4) (mode:=7) (μ:=μ) hi hc h3 (kuO hF hG) (by decide)
  (tMl hF hG hB (tKT ht (4,0,0)) (tKT ht (2,1,0))) hn (by
   intro j
   refine tMp (tMj hb ha (hp j)) (tKF hb ha (hp j)) ?_
   intro he
   have hh:=hp j
   rw[he] at hh
   exact tMo (i:=4) (L:=[(20,(0,0,0)),(-6,(1,0,0)),(1,(2,0,0))])
    hb ha hh (by decide+kernel) rfl)
 omega
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z B s:ℕ}
variable{P Q:Biv k}{H:ahI k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable[CharP k 2130706433]
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
include K₂ in
theorem tKI(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(hu:Raw.index H=4)(hd:H.totalDegree=B)(hb0:5≤B)(hb1:B≤10)
  (ht:Raw.altitude 131071 H=131071*B+s)(hr:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H):
  tKW μ s 160 (B+4) 0 (160*(B+4)*262144-(318*262144+2802129*min 5 (B-3)+241*(131071*(B-3)))) 241:=by
 have he:∀x∈(∅:Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · have hh:=tKV K₂ (a:=0) (b:=2) (d:=B-2) (w:=131071*(B-2)) (s:=s) (μ:=μ)
    hi hc h0 (tKR hd (1,0,1)) (by omega) (tKT ht (1,0,1)) hn (fun t=>tKE hb he (hp t))
   unfold tKW
   apply tKP hc
   omega
 by_cases h1:part H (0,2,0)≠0
 · have hh:=tKV K₂ (a:=0) (b:=2) (d:=B-2) (w:=131071*(B-2)) (s:=s) (μ:=μ)
    hi hc h1 (tKR hd (0,2,0)) (by omega) (tKT ht (0,2,0)) hn (fun t=>tKD hb he (hp t))
   unfold tKW
   apply tKP hc
   omega
 have ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
 by_cases h2:part H (2,1,0)≠0
 · have hh:=tKV K₂ (a:=1) (b:=3) (d:=min 5 (B-3)) (w:=131071*(B-3)) (s:=s) (μ:=μ)
    hi hc h2 (le_min (tKQ hb hr) (tKR hd (2,1,0))) (by omega) (tKT ht (2,1,0)) hn (fun t=>fun i h=>(tKF hb ha (hp t) i h).1)
   unfold tKW
   apply tKP hc
   omega
 have h3:part H (4,0,0)≠0:=(((tKH hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 have hh:=tKV K₂ (a:=1) (b:=4) (d:=5) (w:=131071*(B-4)) (s:=s) (μ:=μ)
  hi hc h3 (tKS hb (4,0,0)) (by omega) (tKT ht (4,0,0)) hn (fun t=>tKG hb ha3 (hp t))
 unfold tKW
 apply tKP hc
 omega
include K₂ in
theorem tKJ(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(hu:Raw.index H=4)(hd:H.totalDegree=11)
  (ht:Raw.altitude 131071 H=131071*11+s)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H):
  tKW μ s 100 15 0 175112192 175 ∨
  tKW μ s 160 (11+4) 6 (160*(11+4)*262144-318*262144-6*2802129-241*(131071*(11-3))) 241 ∨
  tKW μ s 160 (11+4) 7 (160*(11+4)*262144-478*262144-5*2802129-241*(131071*(11-4))) 241:=by
 have he:∀x∈(∅:Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · have hh:=tKM K₂ hi hc hb ht hn hp (.inl h0)
   left
   unfold tKW
   apply tKP hc
   omega
 by_cases h1:part H (0,2,0)≠0
 · have hh:=tKM K₂ hi hc hb ht hn hp (.inr h1)
   left
   unfold tKW
   apply tKP hc
   omega
 have ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
 by_cases h2:part H (2,1,0)≠0
 · exact .inr (tKU K₂ hi hc hb (by decide) ht hn hp ha h2)
 have h3:part H (4,0,0)≠0:=(((tKH hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 have hh:=tKV K₂ (a:=1) (b:=4) (d:=5) (w:=131071*(11-4)) (s:=s) (μ:=μ)
  hi hc h3 (tKS hb (4,0,0)) (by omega) (tKT ht (4,0,0)) hn (fun t=>tKG hb ha3 (hp t))
 left
 unfold tKW
 apply tKP hc
 omega
include K₂ in
theorem tKK(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(hu:Raw.index H=4)(hd:H.totalDegree=B)(hb0:10≤B)(hb1:B≤11)
  (ht:Raw.altitude 131071 H=131071*B+s)(hs:B=11→aTw H≤12)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H):
  tKW μ s 160 (B+4) 0 (if B=10 then 270661888 else 281016817) 241 ∨
  tKW μ s 160 (B+4) 6 (160*(B+4)*262144-318*262144-6*2802129-241*(131071*(B-3))) 241 ∨
  tKW μ s 160 (B+4) 7 (160*(B+4)*262144-478*262144-5*2802129-241*(131071*(B-4))) 241:=by
 have he:∀x∈(∅:Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · have hh₀:(part H (1,0,1)).natDegree≤8:=by
    by_cases hB:B=10
    · exact tKR (hd.trans hB) (1,0,1)
    exact tKO (1,0,1) (hs (by omega))
   have hh:=tKV K₂ (a:=0) (b:=2) (d:=8) (w:=131071*(B-2)) (s:=s) (μ:=μ)
    hi hc h0 hh₀ (by omega) (tKT ht (1,0,1)) hn (fun t=>tKE hb he (hp t))
   left
   unfold tKW
   apply tKP hc
   split_ifs<;>omega
 by_cases h1:part H (0,2,0)≠0
 · have hh₀:(part H (0,2,0)).natDegree≤8:=by
    by_cases hB:B=10
    · exact tKR (hd.trans hB) (0,2,0)
    exact tKO (0,2,0) (hs (by omega))
   have hh:=tKV K₂ (a:=0) (b:=2) (d:=8) (w:=131071*(B-2)) (s:=s) (μ:=μ)
    hi hc h1 hh₀ (by omega) (tKT ht (0,2,0)) hn (fun t=>tKD hb he (hp t))
   left
   unfold tKW
   apply tKP hc
   split_ifs<;>omega
 have ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
 by_cases h2:part H (2,1,0)≠0
 · exact .inr (tKU K₂ hi hc hb hb0 ht hn hp ha h2)
 have h3:part H (4,0,0)≠0:=(((tKH hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 have hh:=tKV K₂ (a:=1) (b:=4) (d:=5) (w:=131071*(B-4)) (s:=s) (μ:=μ)
  hi hc h3 (tKS hb (4,0,0)) (by omega) (tKT ht (4,0,0)) hn (fun t=>tKG hb ha3 (hp t))
 left
 unfold tKW
 apply tKP hc
 split_ifs<;>omega
include K₂ in
theorem tKL(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hb:Box H)(hu:Raw.index H=4)(hd:H.totalDegree=10)(hs:s≤124290)
  (ht:Raw.altitude 131071 H=131071*10+s)(hr:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,aGg (pin t)^(μ t)∣aHn (pin t) (msg t) H):
  tKW μ s 6 14 0 10076998 9:=by
 have he:∀x∈(∅:Finset Col),part H x=0:=by simp
 by_cases h0:part H (1,0,1)≠0
 · have hh:=tKV K₂ (a:=0) (b:=2) (d:=10-2) (w:=131071*(10-2)) (s:=s) (μ:=μ)
    hi hc h0 (tKR hd (1,0,1)) (by omega) (tKT ht (1,0,1)) hn (fun t=>tKE hb he (hp t))
   unfold tKW
   apply tKP hc
   omega
 by_cases h1:part H (0,2,0)≠0
 · have hh:=tKV K₂ (a:=0) (b:=2) (d:=10-2) (w:=131071*(10-2)) (s:=s) (μ:=μ)
    hi hc h1 (tKR hd (0,2,0)) (by omega) (tKT ht (0,2,0)) hn (fun t=>tKD hb he (hp t))
   unfold tKW
   apply tKP hc
   omega
 have ha:∀x∈({(1,0,1),(0,2,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
 by_cases h2:part H (2,1,0)≠0
 · have hh:=tKN K₂ hi hc hb hr ht hs hn hp ha h2
   unfold tKW
   apply tKP hc
   omega
 have h3:part H (4,0,0)≠0:=(((tKH hu hb).resolve_left h0).resolve_left h1).resolve_left h2
 have ha3:∀x∈({(1,0,1),(0,2,0),(2,1,0)}:Finset Col),part H x=0:=by
  simp only[mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact not_not.mp h0
  · exact not_not.mp h1
  · exact not_not.mp h2
 have hh:=tKV K₂ (a:=1) (b:=4) (d:=5) (w:=131071*(10-4)) (s:=s) (μ:=μ)
  hi hc h3 (tKS hb (4,0,0)) (by omega) (tKT ht (4,0,0)) hn (fun t=>tKG hb ha3 (hp t))
 unfold tKW
 apply tKP hc
 omega
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z B s:ℕ}
variable{P Q:Biv k}{H:ahI k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable[CharP k 2130706433]
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
variable{x:Shape}
theorem tQq{M v agx rate:ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(he:Finsupp.weight slope x=aTw H)
  (hm:x 0+v≤M)
  (hz:agx+Raw.altitude 131071 H*v≤262144*v+131071*x.degree*v+rate*s):
  tKW μ s 1 M 0 agx rate:=by
 have hh:262144*v+131071*x.degree*v≤(∑i,(M-μ i))+Raw.altitude 131071 H*v:=
  aaa.adH.Four.tQD hi hc hp hx he hm
 simp only[tKW,tMs,tMP,one_mul,show ¬(0:ℕ)=6 by decide,
  show ¬(0:ℕ)=7 by decide,false_and,or_false,if_false,mul_zero,tsub_zero]
 omega
theorem tQK(hd:H.totalDegree=B)(hu:Raw.index H=4)
  (hb:5≤B):
  ∃x∈H.support,Finsupp.weight slope x=aTw H∧x.degree≤B ∧
   x.degree+(x 1+x 2+x 3)=aTw H∧x 1+x 2+x 3≤4∧x.degree=x 0+x 1+x 2+x 3:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hd;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (Finsupp.weight slope)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 refine⟨x,hx,ht,ha.trans_eq hd,(aei x).symm.trans ht,?_,adW x⟩
 rw[ad8] at hw
 omega
theorem tQm(hx:x∈H.support)(hd:n≤x.degree)
  (hv:¬x 1+x 2+x 3≤2)(hs:aTw H≤n+3):
  x.degree=n∧x 0+3=n∧Finsupp.weight slope x=aTw H∧aTw H=n+3:=by
 have ht:Finsupp.weight slope x≤aTw H:=
  Finset.le_sup (f:=Finsupp.weight slope) hx
 have hu:=adW x
 rw[aei] at ht ⊢
 omega
theorem tQs(hl:aTw H≤n+2)(hx:x∈H.support)
  (hd:n≤x.degree):x 1+x 2+x 3≤2:=by
 have ht:Finsupp.weight slope x≤aTw H:=
  Finset.le_sup (f:=Finsupp.weight slope) hx
 rw[aei] at ht
 omega
theorem tQJ(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=4)(hd:H.totalDegree=9)
  (ht:Raw.altitude 131071 H=131071*9+s)(hg:13≤aTw H):
  tKW μ s 1 7 0 262144 1:=by
 obtain⟨x,hx,he,ha,hb,hw,hy⟩:=tQK hd hu (by decide)
 exact tQq (v:=1) hi hc hp hx he (by omega) (by omega)
theorem tQr(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=4)(hd:H.totalDegree=10)
  (ht:Raw.altitude 131071 H=131071*10+s)(hg:13≤aTw H):
  tKW μ s 1 8 0 (if 14≤aTw H then 524288 else 262142) 2:=by
 obtain⟨x,hx,he,ha,hb,hw,hy⟩:=tQK hd hu (by decide)
 split
 · exact tQq (v:=2) hi hc hp hx he (by omega) (by omega)
 by_cases hn:x.degree=10
 · exact tQq (v:=1) hi hc hp hx he (by omega) (by omega)
 exact tQq (v:=2) hi hc hp hx he (by omega) (by omega)
theorem tQg(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=4)(hd:H.totalDegree=11)
  (ht:Raw.altitude 131071 H=131071*11+s)(hg:14≤aTw H):
  tKW μ s 1 9 0 262144 2:=by
 obtain⟨x,hx,he,ha,hb,hw,hy⟩:=tQK hd hu (by decide)
 by_cases hn:x.degree=11
 · exact tQq (v:=1) hi hc hp hx he (by omega) (by omega)
 exact tQq (v:=2) hi hc hp hx he (by omega) (by omega)
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z B s:ℕ}
variable{P Q:Biv k}{H:ahI k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable[CharP k 2130706433]
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
structure tMz where
 U:ℕ
 J:ℕ
 cut:ℕ
 pre:ℕ
 rate:ℕ
def tMI(B mode G:ℕ):tMz:=
 match mode with
 | 0=>if B=9 then ⟨1,7,0,262144,1⟩
     else if B=10 then ⟨1,8,0,if 14≤G then 524288 else 262142,2⟩
     else ⟨1,9,0,0,1⟩
 | 1=>⟨160,B+4,0,160*(B+4)*262144-(318*262144+2802129*min 5 (B-3)+241*(131071*(B-3))),241⟩
 | 2=>⟨1,8,0,262144,1⟩
 | 3=>⟨1,9,0,262146,2⟩
 | 4=>⟨100,15,0,175112192,175⟩
 | 5=>⟨160,B+4,0,if B=10 then 270661888 else 281016817,241⟩
 | 6=>⟨160,B+4,6,160*(B+4)*262144-318*262144-6*2802129-241*(131071*(B-3)),241⟩
 | 7=>⟨160,B+4,7,160*(B+4)*262144-478*262144-5*2802129-241*(131071*(B-4)),241⟩
 | 8=>⟨6,14,0,10076998,9⟩
 | _=>⟨1,9,0,262144,2⟩
def tNa(B G s:ℕ):Prop:=
 12≤G∧G≤13∧((B=10∧124291≤s)∨(B=11∧s≤14219))
def iet(B mode G s:ℕ):Prop:=
 match mode with
 | 0=>(B=9∧12≤G)∨(B=10∧(14≤G∨(12≤G∧s≤124290))) ∨
     (B=11∧(G=11∨(G≤13∧14220≤s)))
 | 1=>(B≤9∧G≤12)∨(B=10∧G≤11)
 | 2=>B=10∧G=13∧124291≤s
 | 3=>B=11∧G=13∧s≤14219
 | 4=>B=11∧G=13∧s≤14219
 | 5=>tNa B G s∧(B=11→G≤12)
 | 6=>tNa B G s
 | 7=>tNa B G s
 | 8=>B=10∧G=12∧s≤124290
 | _=>B=11∧14≤G
def gfw(μ:ι→ℕ)(B mode G s:ℕ):Prop:=
 let f:=tMI B mode G
 tKW μ s f.U f.J f.cut f.pre f.rate
def tQi(μ:ι→ℕ)(B G s:ℕ):Prop:=
 ∃mode,mode≤9∧iet B mode G s∧gfw μ B mode G s
theorem tQn(hs:(B≤9∧n≤12)∨(B=10∧n≤11))
  (he:gfw μ B 1 n s):tQi μ B n s:=
 ⟨1,by decide,hs,he⟩
theorem tQp(hj:tNa B n s)(hg:B=11→n≤12)
  (he:gfw μ B 5 n s∨gfw μ B 6 n s∨gfw μ B 7 n s):
  tQi μ B n s:=by
 rcases he with h|h|h
 · exact⟨5,by decide,⟨hj,hg⟩,h⟩
 · exact⟨6,by decide,hj,h⟩
 exact⟨7,by decide,hj,h⟩
theorem tQo(hs:s≤14219)(hg:n=13)
  (he:gfw μ 11 4 n s∨gfw μ 11 6 n s∨gfw μ 11 7 n s):
  tQi μ 11 n s:=by
 have hj:tNa 11 n s:=by unfold tNa;omega
 rcases he with h|h|h
 · exact⟨4,by decide,⟨rfl,hg,hs⟩,h⟩
 · exact⟨6,by decide,hj,h⟩
 exact⟨7,by decide,hj,h⟩
include K₂ in
theorem tQt(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hu:Raw.index H=4)(hd:H.totalDegree=B)(hb0:5≤B)(hb1:B≤9)
  (ht:Raw.altitude 131071 H=131071*B+s)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,ajj (pin t) (msg t) H (μ t)):
  tQi μ B (aTw H) s:=by
 obtain⟨hl,hh⟩:=aTr H
 rw[hd] at hl hh
 change aTw H≤B+Raw.index H at hh
 rw[hu] at hh
 have hq:=fun i=>(hp i).divides
 by_cases hg:13≤aTw H
 · have he:B=9:=by omega
   rw[he] at hd ht ⊢
   exact⟨0,by decide,Or.inl ⟨rfl,by omega⟩,tQJ hi hc hp hu hd ht hg⟩
 have hb:Box H:=tQl (hd.le.trans (by omega)) hu (fun x hx h=>
  tQs (n:=10) (by omega) hx h)
 by_cases hr:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2
 · apply tQn (.inl ⟨hb1,by omega⟩)
   exact tKI K₂ hi hc hb hu hd hb0 (by omega) ht hr hn hq
 push Not at hr
 obtain⟨x,hx,hdx,hv⟩:=hr
 have hh₁:x.degree≤B:=(le_totalDegree hx).trans_eq hd
 obtain⟨he,hy,htop,hg₁⟩:=tQm (n:=9) hx hdx.ge (by omega) (by omega)
 have hB:B=9:=by omega
 rw[hB] at ht ⊢
 refine⟨0,by decide,Or.inl ⟨rfl,hg₁.ge⟩,?_⟩
 change tKW μ s 1 7 0 262144 1
 exact tQq (v:=1) hi hc hp hx htop (by omega) (by omega)
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ce2.tKC
open Finset MvPolynomial aaa aaa.adI aaa.adH abk.Geometry.anM
open ce2.ce0
open scoped Classical
variable{k:Type} [Field k]{a b c d i l m n h q u v w y z B s:ℕ}
variable{P Q:Biv k}{H:ahI k}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable[CharP k 2130706433]
variable(K₂:Type)[Field K₂][Algebra (Polynomial k) K₂][IsFractionRing (Polynomial k) K₂]
 [CharP K₂ 2130706433]
include K₂ in
theorem tQj(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hu:Raw.index H=4)(hd:H.totalDegree=10)
  (ht:Raw.altitude 131071 H=131071*10+s)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,ajj (pin t) (msg t) H (μ t)):
  tQi μ 10 (aTw H) s:=by
 obtain⟨hl,hh⟩:=aTr H
 rw[hd] at hl hh
 change aTw H≤10+Raw.index H at hh
 rw[hu] at hh
 have hq:=fun i=>(hp i).divides
 by_cases hg:14≤aTw H
 · exact⟨0,by decide,Or.inr (.inl ⟨rfl,.inl hg⟩),tQr hi hc hp hu hd ht (by omega)⟩
 by_cases hg₁:aTw H≤11
 · have hb:=tQl (hd.le.trans Dp) hu (fun x hx h=>
    tQs (n:=10) (by omega) hx h)
   apply tQn (.inr ⟨rfl,hg₁⟩)
   exact tKI K₂ hi hc hb hu hd Dp Dp ht
    (fun x hx h=>tQs (n:=9) hg₁ hx h.ge) hn hq
 by_cases hs:s≤124290
 · have h₀:iet 10 0 (aTw H) s:=Or.inr (.inl ⟨rfl,.inr ⟨by omega,hs⟩⟩)
   by_cases hg₂:13≤aTw H
   · exact⟨0,by decide,h₀,tQr hi hc hp hu hd ht hg₂⟩
   by_cases hr:∀x∈H.support,x.degree=9→x 1+x 2+x 3≤2
   · have hb:=tQl (hd.le.trans Dp) hu (fun x hx h=>
      tQs (n:=10) (by omega) hx h)
     exact⟨8,by decide,⟨rfl,by omega,hs⟩,tKL K₂ hi hc hb hu hd hs ht hr hn hq⟩
   push Not at hr
   obtain⟨x,hx,hdx,hv⟩:=hr
   obtain⟨he,hy,htop,hg₃⟩:=tQm (n:=9) hx hdx.ge (by omega) (by omega)
   refine⟨0,by decide,h₀,?_⟩
   change tKW μ s 1 8 0 (if 14≤aTw H then 524288 else 262142) 2
   rw[if_neg hg]
   exact tQq (v:=2) hi hc hp hx htop (by omega) (by omega)
 by_cases hr:∀x∈H.support,10≤x.degree→x 1+x 2+x 3≤2
 · have hb:=tQl (hd.le.trans Dp) hu hr
   apply tQp (by unfold tNa;omega) (by omega)
   exact tKK K₂ hi hc hb hu hd Dp Dp ht (by omega) hn hq
 push Not at hr
 obtain⟨x,hx,hdx,hv⟩:=hr
 obtain⟨he,hy,htop,hg₂⟩:=tQm (n:=10) hx hdx (by omega) (by omega)
 refine⟨2,by decide,⟨rfl,hg₂,by omega⟩,?_⟩
 change tKW μ s 1 8 0 262144 1
 exact tQq (v:=1) hi hc hp hx htop (by omega) (by omega)
include K₂ in
theorem tQk (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hu : Raw.index H=4) (hd : H.totalDegree=11)
    (ht : Raw.altitude 131071 H=131071*11+s)
    (hn : ∀ F : Biv k,F≠0 → 0<F.natDegree → F.natDegree≤9 → tKr pin msg F)
    (hp : ∀ t,ajj (pin t) (msg t) H (μ t)) :
    tQi μ 11 (aTw H) s := by
  obtain ⟨hl,hh⟩ := aTr H
  rw [hd] at hl hh
  change aTw H ≤ 11+Raw.index H at hh
  rw [hu] at hh
  have hq := fun i => (hp i).divides
  by_cases hg : 14≤aTw H
  · exact ⟨9,by decide,⟨rfl,hg⟩,tQg hi hc hp hu hd ht hg⟩
  by_cases hl₁ : aTw H=11 ∨ 14220≤s
  · refine ⟨0,by decide,Or.inr (.inr ⟨rfl,by omega⟩),?_⟩
    change tKW μ s 1 9 0 0 1
    exact Nat.zero_le _
  by_cases hr : ∀ x∈H.support,10≤x.degree → x 1+x 2+x 3≤2
  · have hb := tQl hd.le hu hr
    by_cases hg₁ : aTw H≤12
    · apply tQp (by unfold tNa;omega) (by omega)
      exact tKK K₂ hi hc hb hu hd Dp Dp ht (by omega) hn hq
    apply tQo (by omega) (by omega)
    exact tKJ K₂ hi hc hb hu hd ht hn hq
  push Not at hr
  obtain ⟨x,hx,hdx,hv⟩ := hr
  obtain ⟨he,hy,htop,hg₂⟩ := tQm (n:=10) hx hdx (by omega) (by omega)
  refine ⟨3,by decide,⟨rfl,hg₂,by omega⟩,?_⟩
  change tKW μ s 1 9 0 262146 2
  exact tQq (v:=2) hi hc hp hx htop (by omega) (by omega)
include K₂ in
theorem tQh(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hu:Raw.index H=4)(hd:H.totalDegree=B)(hb0:5≤B)(hb1:B≤11)
  (ht:Raw.altitude 131071 H=131071*B+s)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤9→tKr pin msg F)
  (hp:∀t,ajj (pin t) (msg t) H (μ t)):
  tQi μ B (aTw H) s:=by
 by_cases hs:B≤9
 · exact tQt K₂ hi hc hu hd hb0 hs ht hn hp
 by_cases hb:B=10
 · rw[hb] at hd ht ⊢
   exact tQj K₂ hi hc hu hd ht hn hp
 have he:B=11:=by omega
 rw[he] at hd ht ⊢
 exact tQk K₂ hi hc hu hd ht hn hp
end ce2.tKC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Four
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open ce2.tKC (tMz tMs tMI tKW gfw)
variable{B:ℕ}
def tRE(_B:ℕ)(aav:tMz)(j:ℕ):=tMs aav.U aav.J aav.cut j
def kRL(_B:ℕ)(aav:tMz)(_l:ℕ):=aav.pre
def m7d(_B:ℕ)(aav:tMz):=aav.rate
def tRF(B:ℕ)(aav:tMz)(_l _r i:ℕ):ℕ:=
 kRL B aav _l-m7d B aav*(i-131071*B)
def tML(B:ℕ)(aav:tMz)(f i δ:ℕ):ℕ:=
 δ+m7d B aav*f*(i-131071*B)
variable{aav:tMz}
def tRD(B:ℕ)(aav:tMz)(a w z p y l r m e U f j:ℕ):=
 decide (B≤a∧4≤w∧1≤z∧r≤p∧l≤a+w-y∧tRE B aav j*f≤U) &&
 Flat.biL (a-B) (w-4) m && biL (a-B) (w-4) (z-1) (p-r) m &&
 tQG B a w z p y l r (m-e*j) j (U-tRE B aav j*f)
def tRI(B:ℕ)(aav:tMz)(a w z p y l r m e U f:ℕ):=
 Flat.check (fun j=>
  let x:=extra a w z p y l r (m-e*j) j
  tRD B aav (a+x) w z p (y+x) l r m e U f j) (B+5)
theorem tRH[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:tRD B aav a w z p Y₀ l r m e n f j=true)
  (hp:ajj α β H j)(hj:j≤(B+4))(d N:ℕ):
  tQy B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)+tRE B aav j*f≤n:=by
 simp only[tRD,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hb,hw,hz,hr,hl,hn⟩,ht⟩,hc⟩,he⟩:=h
 suffices hh:tQy B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)≤n-tRE B aav j*f by omega
 unfold tQG at he
 unfold column height
 by_cases h0:ce3 w (m-e*j) j
 · simp only[if_pos h0] at he ⊢
   unfold tQy
   obtain⟨t,ht,hB⟩:=Flat.biM ht
   simp only[Flat.bkk,Bool.and_eq_true,decide_eq_true_eq] at he
   obtain⟨⟨hy,hi,hv⟩,hs⟩:=he
   have hc':a+w-Y₀≤Flat.jXL B 4 a w Y₀ (m-e*j):=
    Nat.sub_le_sub_left (min_le_left ..) _
   have hb':H∈frame k B 4 4 4 l:=
    bgr.mpr ⟨(bgr.mp hH).1,hu.le,(bh5 H).1.trans hu.le,
     (bh5 H).2.trans hu.le,(bgr.mp hH).2.2.2.2⟩
   have hl':atj k a w z p (a+w-Y₀) d N ≤
     frame k a w w w (Flat.jXL B 4 a w Y₀ (m-e*j)):=by
    intro P hP
    obtain⟨h₁,h₂,_,_,h₅⟩:=bgr.mp (bgv hP)
    exact bgr.mpr ⟨h₁,h₂,(bh5 P).1.trans h₂,(bh5 P).2.trans h₂,h₅.trans hc'⟩
   have hx:=bmJ hb' hb hw hw hw (hl.trans hc') hp hB
    (show m-e*j-j≤t by omega) _ hl'
   apply Nat.le_of_add_le_add_right
   refine hx.trans ?_
   unfold Flat.jXL
   rw[show a+w-Flat.bkf B 4 a w Y₀ (m-e*j)-l =
     a-B+(w-4)-(Flat.bkf B 4 a w Y₀ (m-e*j)+l-(B+4)) by omega]
   exact Flat.step_sound (Flat.bki hi) (Flat.bki hv) hs
 simp only[if_neg h0] at he ⊢
 unfold tQy
 obtain⟨t,hm,hB⟩:=biM hc
 simp only[clipped,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩:=he
 have hc':a+w-Y₀≤a+w-trim B a w z p Y₀ r (m-e*j) j:=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':atj k a w z p (a+w-Y₀) d N ≤
   frame k a w z p (a+w-trim B a w z p Y₀ r (m-e*j) j):=by
  intro P hP
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=bgr.mp (bgv hP)
  exact bgr.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
 have hx:=bmJ hH hb hw hz hr (hl.trans hc') hp hB
  (show m-e*j-j≤t by omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 rw[show a+w-trim B a w z p Y₀ r (m-e*j) j-l =
  a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by omega]
 exact bhr hs (bhk hi) (bhk hv) he
theorem tRG[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:tRI B aav a w z p Y₀ l r m e n f=true)
  (hp:ajj α β H j)(hj:j≤(B+4))(d N:ℕ):
  let x:=extra a w z p Y₀ l r (m-e*j) j
  finrank k ((atj k a w z p (a+w-Y₀) d N).map
   (bmI H α β (a+x-B) (w-4) (column w (z-1) (m-e*j) j)
    (column w (p-r) (m-e*j) j) (height B (a+x) w z p (Y₀+x) r (m-e*j) j-l) (m-e*j))) +
    tRE B aav j*f≤n:=by
 let x:=extra a w z p Y₀ l r (m-e*j) j
 have hc:tRD B aav (a+x) w z p (Y₀+x) l r m e n f j=true:=
  by unfold tRI at h;have h₀:=Flat.checked h (by omega:j<(B+5));exact h₀
 have he:=tRH hH hu hc hp hj d N
 have hi:atj k a w z p (a+w-Y₀) d N≤atj k (a+x) w z p (a+x+w-(Y₀+x)) d N:=by
  intro F hF
  refine blq.mpr fun u hu=> ?_
  obtain⟨ht,hh⟩:=blq.mp hF u hu
  obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=afH.mp ht
  exact⟨afH.mpr ⟨h₀.trans (Nat.le_add_right ..),h₁,h₂,h₃,by omega⟩,hh⟩
 unfold tQy at he
 exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hi)) _) he
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ} [CharP k 2130706433]
def tMM(B:ℕ)(aav:tMz)(a w z p y l r m e U f i δ:ℕ):=
 tRI B aav a w z p y l r m e U f && decide (
  262144*U≤δ+kRL B aav l*f)
theorem tRJ(hh:Raw.Atom R H)(hi:Function.Injective pin)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hb:H.totalDegree=B)(hu:Raw.index H=4)(ht:bgm.bgp H=1)
  (hr:aag.aeA H=r)(hs:aTw H=l)
  (hP:tRF B aav l r (altitude 131071 H)≤ ∑i,tRE B aav (μ i))
  (hm:tMM B aav a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
  (hg:aTh B a w z p Y₀ l r q (altitude 131071 H) (tML B aav f (altitude 131071 H) δ)):
  ∃F∈awu k a w w 131071 q,¬H∣F∧aKr pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k B 4 1 r l:=
  bgr.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
 rw[tMM,Bool.and_eq_true,decide_eq_true_eq] at hm
 have h₀:volume a w z p (a+w-Y₀) 131071 q≤tML B aav f (altitude 131071 H) δ +
   finrank k (bmL pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q):=by
  let col₁ i:=column w (z-1) (m-e*μ i) (μ i)
  let col₂ i:=column w (p-r) (m-e*μ i) (μ i)
  let dx i:=extra a w z p Y₀ l r (m-e*μ i) (μ i)
  let col₃ i:=height B (a+dx i) w z p (Y₀+dx i) r (m-e*μ i) (μ i)-l
  let g (i:ι):=bmI H (pin i) (msg i) (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
   (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  let S:=atj k a w z p (a+w-Y₀) 131071 q
  have ha:=aHb (V:=atj k a w z p (a+w-Y₀) 131071 q)
   (W:=bmL pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
    intro F hF ha
    refine bmH.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=bmK.mp (ha i)
    exact⟨G,hg⟩)
  rw[bln] at ha
  refine ha.trans (Nat.add_le_add_right ?_ _)
  have hlocal:(∑i,finrank k (S.map (g i)))+(∑i,tRE B aav (μ i))*f≤262144*n:=by
   rw[sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
   refine sum_le_sum fun i _=>tRG hf hu hm.1 (hp i) ?_ 131071 q
   have:=aHV hh (hp i).divides
   omega
  have hsum:=Nat.mul_le_mul_right f hP
  have ad4:=hm.2
  change (∑i,finrank k (S.map (g i)))≤tML B aav f (altitude 131071 H) δ
  have hbase:kRL B aav l≤tRF B aav l r (altitude 131071 H) +
    m7d B aav*(altitude 131071 H-131071*B):=by unfold tRF;omega
  have hfee:=Nat.mul_le_mul_right f hbase
  rw[Nat.add_mul,show m7d B aav*(altitude 131071 H-131071*B)*f =
   m7d B aav*f*(altitude 131071 H-131071*B) by ring] at hfee
  unfold tML
  omega
 by_contra! h
 have he:bmL pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
   bmX H a w z p (a+w-Y₀) 1 r l 131071 q:=by
  intro F hF
  obtain⟨hS,hc⟩:=bmH.mp hF
  apply bmV (.inl ht) (.inl hr) (.inl hs) hS
  by_contra hn
  exact h F (blp hS) hn hc
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=ahI k) he).trans (bmY ..)
 rw[hb,hu] at h₁
 exact(show ¬ volume a w z p (a+w-Y₀) 131071 q≤_ from Nat.not_le.mpr hg)
  (h₀.trans (Nat.add_le_add_left h₁ _))
theorem pt3(hd:j=131071*B+s)(he:gfw μ B m l s):
  tRF B (tMI B m l) l r j≤ ∑i,tRE B (tMI B m l) (μ i):=by
 simp only[gfw,tKW] at he
 unfold tRF kRL m7d tRE
 rw[hd,Nat.add_sub_cancel_left]
 omega
end aaa.adH.Four
end
end
section
set_option backward.isDefEq.respectTransparency false
open aaa
noncomputable section
namespace ce2.tLc
section
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
section
def aTy(p q a b c:ℕ):=(p+q)*b=p*a+q*c
def aTx(p q a b c:ℕ):=(p+q)*b≤p*a+q*c
theorem weights(hl:a≤b)(hh:b≤c):∃p q,0<p+q∧aTy p q a b c:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hl
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hh
 by_cases hz:0<t+s
 · exact⟨t,s,hz,by unfold aTy;ring⟩
 exact⟨1,0,by decide,by unfold aTy;simp;omega⟩
theorem aTy.below(h:aTy p q a b c):aTx p q a b c:=h.le
theorem aTy.fixed(p q u:ℕ):aTy p q u u u:=Nat.add_mul _ _ _
theorem aTy.add(h:aTy p q a b c)(k:aTy p q i j l):
  aTy p q (a+i) (b+j) (c+l):=by
 unfold aTy at *
 rw[Nat.mul_add,h,k]
 ring
theorem aTy.scale(h:aTy p q a b c)(v:ℕ):
  aTy p q (v*a) (v*b) (v*c):=by
 unfold aTy at *
 rw[mul_left_comm,h]
 ring
theorem aTy.sub(h:aTy p q a b c)(k:aTy p q i j l)
  (ha:i≤a)(hb:j≤b)(hc:l≤c):
  aTy p q (a-i) (b-j) (c-l):=by
 unfold aTy at *
 have hp:=Nat.mul_le_mul_left p ha
 have hq:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem aTy.cut(h:aTy p q a b c)(k:aTy p q i j l):
  aTx p q (a-i) (b-j) (c-l):=by
 unfold aTx
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem aTx.add(h:aTx p q a b c)(k:aTx p q i j l):
  aTx p q (a+i) (b+j) (c+l):=by
 unfold aTx at *
 rw[Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
 omega
theorem aTx.strict(h:aTx p q a b c)(k:aTy p q i j l)
  (hp:0<p+q)(ha:a< i)(hc:c<l):b<j:=by
 have h₁:=Nat.mul_le_mul_left p ha
 have h₂:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_succ] at h₁ h₂
 refine Nat.lt_of_mul_lt_mul_left (show(p+q)*b<(p+q)*j from ?_)
 unfold aTy at k
 unfold aTx at h
 omega
end
section
variable{L D P Q:ℕ}
theorem aTy.right(h:aTy p q a b c)(d:ℕ):
  aTy p q (a*d) (b*d) (c*d):=by simpa only[mul_comm d] using h.scale d
def tLf(d L m e:ℕ):=m*178276-e*(L+178276-d)
def tLd(b u a w n:ℕ):=
 117765^2*ce2.aaq.mv b u (aaa.aeP.ajL b u) a w<720*n
instance (b u a w n:ℕ):Decidable (tLd b u a w n):=by unfold tLd;infer_instance
def allowed(d L m e:ℕ):=
 d≤178276∧e*(L+178276-d)+L≤m*178276
theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩
theorem allowed.fee(h:allowed d L m e):e*(L+178276-d)≤m*178276:=
 (Nat.le_add_right _ _).trans h.2
theorem allowed.limit(h:allowed d L m e):L≤tLf d L m e:=by
 have:=h.2
 unfold tLf
 omega
theorem aTy.aEO(h:aTy p q i j l)(g:aTy p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  aTy p q (tLf a i m e) (tLf b j m e) (tLf c l m e):=by
 have he:=(h.add (aTy.fixed p q 178276)).sub g (hi.1.trans (Nat.le_add_left _ _))
  (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
 exact(aTy.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee
end
end
section
open aaa.adH aaa.adH.Flat Finset
open scoped Classical
variable{a b d e i j l m n p q u w y L δ r x:ℕ}
theorem aTy.tMN(h:aTy p q i j l)(a w r d:ℕ):
  aTx p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,aTx,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (aTy.fixed p q (d*t.degree))
theorem aTy.volume_eq(h:aTy p q i j l)(r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  aTy p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,aTy,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (afH.mp ht).1
 exact h.sub (aTy.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
def tMC(d L b u a w y r m e δ:ℕ):=
 dNp b u a w y r d (tLf d L m e) L δ
def interval(b u d r n i l a w y m e δ:ℕ):=
 decide ((d≤178276∧e*(l+178276-d)+l≤m*178276)∧d*a≤tLf d l m e∧tLd b u (a+b) (w+u) n) &&
 ajs b u a w y r m e δ &&
 tMC d i b u a w y r m e δ && tMC d l b u a w y r m e δ
def tMA(b u d r n j:ℕ):= ∃a w y m e δ,ajs b u a w y r m e δ=true ∧
  aTh b u a w y r d (tLf d j m e) j δ∧tLd b u (a+b) (w+u) n
theorem tMH(h:interval b u d r n i l a w y m e δ=true)
  (hi:i≤j)(hl:j≤l):tMA b u d r n j:=by
 simp only[interval,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed d l m e at h₃
 refine⟨_,_,_,_,_,_,hm,?_,hb⟩
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.aEO (aTy.fixed p q d) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):d*a≤tLf d k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hr:=(aTy.fixed p q (262144*δ)).below.add
  (he.tMN (a-b) (w-u) (a+w-y-r) d)
 exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (dNq h₁) (dNq h₂)
variable{zCap P G U f:ℕ}
theorem aTy.tMK(h:aTy p q i j l)(a w zCap P r d:ℕ):
  aTx p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,aTx,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (aTy.fixed p q (d*t.degree))
theorem aTy.tMJ(h:aTy p q i j l)(zCap P r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  aTy p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l):=by
 simp only[volume,aTy,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (afH.mp ht).1
 exact h.sub (aTy.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
variable{B:ℕ}
variable{rare:ce2.tKC.tMz}
def aa3(B:ℕ)(rare:ce2.tKC.tMz)(G r i l a w zCap P y m e δ f U:ℕ):=
 decide ((131071≤178276∧e*(l+178276-131071)+l≤m*178276) ∧
  131071*a≤tLf 131071 l m e∧131071*B≤ i∧tLd B 4 (a+B) (w+4) 6986000000000000) &&
 Four.tMM B rare a w zCap P y G r m e U f l δ &&
 Four.dNp B a w zCap P y G r (tLf 131071 i m e) i (Four.tML B rare f i δ) &&
 Four.dNp B a w zCap P y G r (tLf 131071 l m e) l (Four.tML B rare f l δ)
def tMB(B:ℕ)(rare:ce2.tKC.tMz)(G r j:ℕ):= ∃a w zCap P y m e U f δ,
  Four.tMM B rare a w zCap P y G r m e U f j δ=true ∧
  Four.aTh B a w zCap P y G r (tLf 131071 j m e) j (Four.tML B rare f j δ) ∧
  tLd B 4 (a+B) (w+4) 6986000000000000
theorem aP9(h:aa3 B rare G r i l a w zCap P y m e δ f U=true)
  (hi:i≤j)(hl:j≤l):tMB B rare G r j:=by
 simp only[aa3,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,h₀,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed 131071 l m e at h₃
 refine⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
 · exact hm
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.aEO (aTy.fixed p q 131071) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):131071*a≤tLf 131071 k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hs:=hg.sub (aTy.fixed p q (131071*B)) h₀ (h₀.trans hi) (h₀.trans (hi.trans hl))
 have hr:=((aTy.fixed p q δ).add (hs.scale (Four.m7d B rare*f))).below.add
  (he.tMK (a-B) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
 exact hr.strict (hx.tMJ (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (Four.dNq h₁) (Four.dNq h₂)
end
end ce2.tLc
end
namespace ce2.tLc
variable{j:ℕ}
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tMD(hi:655355≤j)(hl:j≤1460000):
  tMB 5 (ce2.tKC.tMI 5 1 5) 5 1 j:=by
 exact aP9 (i:=655355) (l:=1460000) (a:=23518) (w:=10681) (zCap:=2939) (P:=4997)
  (y:=3919) (m:=18357) (e:=117) (δ:=1192763178373962734336) (f:=2196730766644) (U:=6438391366179132) (by decide+kernel) hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tME(hi:1435001≤j)(hl:j≤1457500):
  tMB 10 (ce2.tKC.tMI 10 6 12) 12 1 j:=by
 exact aP9 (i:=1435001) (l:=1457500) (a:=11256) (w:=5328) (zCap:=1774) (P:=2663)
  (y:=1798) (m:=10530) (e:=267) (δ:=93526382762190594973) (f:=9365693011) (U:=366275122027565) (by decide+kernel) hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tMF(hi:1435001≤j)(hl:j≤1457500):
  tMB 10 (ce2.tKC.tMI 10 7 12) 12 1 j:=by
 exact aP9 (i:=1435001) (l:=1457500) (a:=10046) (w:=4790) (zCap:=1412) (P:=2226)
  (y:=1687) (m:=9556) (e:=257) (δ:=59842385616383079893) (f:=6076672251) (U:=234269504698865) (by decide+kernel) hi hl
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tMG(hi:1310710≤j)(hl:j≤1435000):
  tMB 10 (ce2.tKC.tMI 10 8 12) 12 1 j:=by
 exact aP9 (i:=1310710) (l:=1435000) (a:=12526) (w:=5627) (zCap:=1565) (P:=2624)
  (y:=2061) (m:=9210) (e:=0) (δ:=120719622283849779960) (f:=5391495711660) (U:=667761664532685) (by decide+kernel) hi hl
end ce2.tLc
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.c2Q
open Finset
abbrev Tri:=ℕ×ℕ×ℕ
def wt(x:Tri):=x.1+2*x.2.1+3*x.2.2
def size(x:Tri):=x.1+x.2.1+x.2.2
def fzk(x:Tri)(i j r:ℕ):Tri:=
 (i+(x.2.1-j),j+(x.2.2-r),r)
def fzn(n i:ℕ):ℤ:=(-1)^i*n.choose i
def moment(x:Tri)(f:Tri→ℤ):ℤ:=
 ∑i∈range (x.1+1), ∑j∈range (x.2.1+1), ∑r∈range (x.2.2+1),
  fzn x.1 i*fzn x.2.1 j*fzn x.2.2 r*f (fzk x i j r)
def restrict(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+8*x.2.1+32*x.2.2) else 0
def c7z:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,3,0),(2,0,0),(2,0,1),(2,1,0),(2,1,1),(2,2,0),(3,0,0),(3,0,1),(3,1,0),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(5,0,0),(5,1,0),(6,0,0),(7,0,0)]
theorem c7n{x:Tri}(hx:wt x≤7):x∈c7z:=by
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
 c7z.all fun v=>if wt v=u then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k then
   decide (moment x (restrict (stop u k) (table u k v))=(if x=v then 1 else 0))
   else true
  else true
private theorem j7U:rules 6 0=true :=Kq
private theorem j7V:rules 6 1=true :=Kq
private theorem j7W:rules 6 6=true :=Kq
private theorem j7X:rules 7 0=true :=Kq
private theorem j7Y:rules 7 1=true :=Kq
private theorem j7Z:rules 7 2=true :=Kq
private theorem j70:rules 7 7=true :=Kq
theorem j7P{u k:ℕ}(hu:u=6∨u=7){v:Tri}(hv:wt v=u):
  ∃f:Tri→ℤ,(∀x,stop u k<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→moment x f=if x=v then 1 else 0):=by
 let r:=if k<(u+2)/3 then k else u
 have hh:rules u r=true:=by
  rcases hu with rfl|rfl
  · by_cases h:k<2
    · have hr:r=k:=if_pos h
      rw[hr]
      interval_cases k
      · exact j7U
      exact j7V
    · rw[show r=6 from if_neg h]
      exact j7W
  · by_cases h:k<3
    · have hr:r=k:=if_pos h
      rw[hr]
      interval_cases k
      · exact j7X
      · exact j7Y
      exact j7Z
    · rw[show r=7 from if_neg h]
      exact j70
 refine⟨restrict (stop u r) (table u r v),?_,?_⟩
 · intro x he
   have hru:stop u r≤ stop u k:=by unfold stop;dsimp[r];split<;>omega
   exact if_neg (not_le.mpr (hru.trans_lt he))
 intro x hx hk
 have hy:u≤wt x+r:=by dsimp[r];split<;>omega
 have h₀:=List.all_eq_true.mp hh v (c7n (by omega))
 simp only[if_pos hv] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx hy),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def pos(x:Shape):Tri:=(x 1,x 2,x 3)
theorem c6p(x:Shape):wt (pos x)= ord x:=(ad8 x).symm
theorem c6o(x:Shape):x.degree=x 0+size (pos x):=by
 rw[adW];unfold pos size;dsimp;omega
def cell(a b c d:ℕ):Shape:=
 Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c+Finsupp.single 3 d
@[simp] theorem j8o (a b c d:ℕ):pos (cell a b c d)=(b,c,d):=by
 simp[cell,pos,Finsupp.single_apply]
@[simp] theorem j8m (a b c d:ℕ):(cell a b c d).degree=a+b+c+d:=by
 simp[adW,cell,Finsupp.single_apply]
theorem j8M(x:Shape):cell (x 0) (x 1) (x 2) (x 3)=x:=by
 ext i
 fin_cases i<;>simp[cell,Finsupp.single_apply]
theorem j8l(a b c d:ℕ)(P:Polynomial k):
  monomial (cell a b c d) P=cc P*xx 0^a*xx 1^b*xx 2^c*xx 3^d:=by
 simp only[cell,monomial_add_single]
 rw[←zero_add (Finsupp.single (0:Coord) a),monomial_add_single]
 rfl
def fAl(t:ℕ)(f:Tri→ℤ):ahI k →ₗ[Polynomial k] Polynomial k:=
 ∑x∈entries t (3*t) t,
  (if x.degree=t then (f (pos x):Polynomial k) else 0)•lcoeff (Polynomial k) x
theorem j8N(t:ℕ)(f:Tri→ℤ)(G:ahI k):
  fAl t f G= ∑x∈entries t (3*t) t,
   (if x.degree=t then (f (pos x):Polynomial k) else 0)*G.coeff x:=by
 simp only[fAl,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
 rfl
theorem j8p(t:ℕ)(f:Tri→ℤ)(x:Shape)(P:Polynomial k):
  fAl t f (monomial x P)=(if x.degree=t then (f (pos x):Polynomial k) else 0)*P:=by
 rw[j8N]
 simp only[coeff_monomial,mul_ite,mul_zero,Finset.sum_ite_eq]
 split
 · rfl
 next h=>
  have hx:x.degree≠t:=by
   intro hx
   apply h
   apply entry.mpr
   rw[ad8,adW] at *
   omega
  rw[if_neg hx,zero_mul]
theorem c6q{w:ℕ}{f:Tri→ℤ}(hf:∀v,w<wt v→f v=0)
  (h:aGg α^(m+u)∣aH2 α 1 G)(hq:t+w+j≤ m+u):
  aGn α^j∣fAl t f G:=by
 rw[j8N]
 apply Finset.dvd_sum
 intro x hx
 split
 next ht=>
  by_cases hw:w<ord x
  · rw[hf (pos x) ((c6p x).symm ▸ hw),Int.cast_zero,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (aIY h x)) _
 rw[zero_mul]
 exact dvd_zero _
theorem j8q(v:ahI k)(a:Polynomial k)(n:ℕ):
  (v+cc a)^n =
   ∑r∈range (n+1),cc (a^(n-r)*n.choose r)*v^r:=by
 rw[add_pow]
 apply Finset.sum_congr rfl
 intro r _
 rw[map_mul,map_natCast,map_pow]
 ring
theorem j8r(v w:ahI k)(n:ℕ):
  (v-w)^n= ∑r∈range (n+1),cc (fzn n r:Polynomial k)*v^(n-r)*w^r:=by
 rw[sub_eq_add_neg,add_comm,add_pow]
 apply Finset.sum_congr rfl
 intro r _
 simp only[fzn,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
  map_mul,map_pow,map_neg,map_one,map_natCast]
 rw[show -w=(-1:ahI k)*w by ring,mul_pow]
 ring
def scalar(x:Tri):Polynomial k:=(-2)^x.2.1*6^x.2.2
theorem j8n(β:k)(x:Shape)(P:Polynomial k):
  delta β (monomial x P) =
   cc (P*scalar (pos x))*(xx 0+cc (Polynomial.C β))^(x 0) *
    (xx 0-xx 1)^(x 1)*(xx 1-xx 2)^(x 2)*(xx 2-xx 3)^(x 3):=by
 have he:=j8l (x 0) (x 1) (x 2) (x 3) P
 rw[j8M] at he
 rw[he]
 simp only[delta,map_mul,map_pow,aeval_X,algHom_C,algebraMap_eq]
 simp[scalar,pos,mul_pow]
 rw[show xx 2-xx 1=(-(1:ahI k))*(xx 1-xx 2) by ring,mul_pow]
 ring
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem j8s(f:Tri→ℤ)(t a b c h:ℕ)(P:Polynomial k):
  fAl t f (cc P*xx 0^h*(xx 0-xx 1)^a*(xx 1-xx 2)^b*(xx 2-xx 3)^c) =
   (if h+(a+b+c)=t then P else 0)*(moment (a,b,c) f:Polynomial k):=by
 simp only[moment,Int.cast_sum,Finset.mul_sum]
 rw[j8r,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
 refine Finset.sum_congr rfl fun i hi=> ?_
 rw[j8r,Finset.mul_sum,Finset.sum_mul,map_sum]
 refine Finset.sum_congr rfl fun j hj=> ?_
 rw[j8r,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun r hr=> ?_
 rw[mem_range] at hi hj hr
 have he:cc P*xx 0^h*(cc (fzn a i)*xx 0^(a-i)*xx 1^i) *
   (cc (fzn b j)*xx 1^(b-j)*xx 2^j) *
   (cc (fzn c r)*xx 2^(c-r)*xx 3^r) =
   monomial (cell (h+(a-i)) (i+(b-j)) (j+(c-r)) r)
    (P*(fzn a i*fzn b j*fzn c r:ℤ)):=by
  rw[j8l]
  simp only[pow_add,Int.cast_mul,map_mul]
  ring
 rw[he,j8p,j8m,j8o]
 rw[show h+(a-i)+(i+(b-j))+(j+(c-r))+r=h+(a+b+c) by omega]
 simp only[fzk,Int.cast_mul]
 split<;>ring
def j7Q(β:k)(t:ℕ)(x:Shape):Polynomial k:=
 ∑h∈range (x 0+1),if h+size (pos x)=t then
  (Polynomial.C β)^(x 0-h)*(x 0).choose h else 0
theorem j7R(β:k)(x:Shape)(j:ℕ)(P:Polynomial k):
  P*j7Q β (size (pos x)+j) x =
   (Polynomial.taylor (Polynomial.C β) (Polynomial.monomial (x 0) P)).coeff j:=by
 rw[j7Q,Polynomial.taylor_monomial,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 simp_rw [show ∀h,(h+size (pos x)=size (pos x)+j)↔j=h by intro h;omega]
 rw[Finset.sum_ite_eq]
 split
 · rfl
 next hn=>
  rw[mem_range] at hn
  rw[Nat.choose_eq_zero_of_lt (by omega:x 0<j),Nat.cast_zero,mul_zero,mul_zero,mul_zero]
theorem fAm(f:Tri→ℤ)(β:k)(t:ℕ)(x:Shape)(P:Polynomial k):
  fAl t f (delta β (monomial x P)) =
   P*j7Q β t x*scalar (pos x)*(moment (pos x) f:Polynomial k):=by
 rw[j8n,j8q,j7Q]
 simp only[Finset.sum_mul,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun h _=> ?_
 rw[←mul_assoc,←map_mul,j8s]
 simp only[size,pos]
 split<;>ring
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
theorem asp{a:ℕ}(hg:G∈box k a u u)(he:aH2 α 0 G=aGg α^u*H)
  (x:Shape)(hx:wt (pos x)≤u):
  G.coeff x=aGn α^(u-wt (pos x))*H.coeff x:=by
 have hy:=congrArg (fun P:ahI k=>P.coeff x) he
 rw[aH3,zero_mul,add_zero,aGg,←map_pow,MvPolynomial.coeff_C_mul] at hy
 apply mul_left_cancel₀ (pow_ne_zero (ord x) (show aGn α≠0 from Polynomial.X_sub_C_ne_zero α))
 rw[←mul_assoc,←pow_add,←c6p x,Nat.add_sub_of_le hx]
 rwa[c6p]
@[simp] theorem c6m (ν:Shape) (r:ℕ):pos (ν+Finsupp.single 0 r)=pos ν:=by
 simp[pos,Finsupp.single_apply]
theorem j7T(ν x:Shape)(hν:ν 0=0)(hx:pos x=pos ν):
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
 · rw[if_pos (c6m ..),Polynomial.coeff_monomial]
   simp[hν]
 · intro x hx hnx
   split
   next he=>
    rw[Polynomial.coeff_monomial]
    have hr:x 0≠r:=fun hr=>hnx ((j7T ν x hν he).trans (by rw[hr]))
    simp[hr,Ne.symm hr,Finsupp.single_apply]
   exact Polynomial.coeff_zero _
 · intro hx
   simp[MvPolynomial.notMem_support_iff.mp hx]
theorem fAp(hν:ν 0=0){h:Poly}
  (he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))(β:k)(j:ℕ):
  (Polynomial.taylor (Polynomial.C β) h).coeff j =
   ∑x∈G.support,if pos x=pos ν then
    G.coeff x*j7Q β (size (pos ν)+j) x else 0:=by
 rw[gather hν he,map_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro x _
 split
 next hx=>rw[←hx,j7R]
 rw[map_zero,Polynomial.coeff_zero]
theorem fAn[CharP k 2130706433](v:Tri):IsUnit (scalar (k:=k) v):=by
 obtain⟨s⟩:=aI0 k
 have h2:IsUnit (2:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.A,s.left⟩
 have h6:IsUnit (6:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.B,s.right⟩
 exact(h2.neg.pow _).mul (h6.pow _)
theorem j7O(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:aH2 α 0 G=aGg α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→moment x f=if x=pos ν then 1 else 0)
  (β:k)(j:ℕ):
  aGn α^(b+1)∣fAl (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*scalar (pos ν):=by
 rw[fAp hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(c6p x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[fAm]
 by_cases hk:u≤wt (pos x)+b
 · rw[hf _ ho hk]
   split
   next hv=>rw[hv,Int.cast_one,mul_one,sub_self];exact dvd_zero _
   rw[Int.cast_zero,mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:aGn α^(b+1)∣G.coeff x:=by
  rw[asp hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem j7S[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+(u+2)/3≤ν.degree+2*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 obtain⟨f,hf,hf'⟩:=j7P (k:=z) hu h₀
 have h₁:=j7O hν h₀ he' hg hG hf' β j
 have h₂:m+u<(size (pos ν)+j)+stop u z+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (fAn (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 dsimp only[stop] at h₂
 change m≤ν.degree+z+j∧m+(u+2)/3≤ν.degree+2*z+j
 omega
open ce2.ce0 in
theorem fRg[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m):
  m≤ν.degree+level α β 1 h∧m+(u+2)/3≤ν.degree+level α β 2 h:=by
 constructor
 · obtain⟨j,hj,h⟩:=c5L hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(j7S hu hν hw hH he hm hj).1
 obtain⟨j,hj,h⟩:=c5L hne α β 2
 rw[h,←add_assoc ν.degree]
 exact(j7S hu hν hw hH he hm hj).2
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q.fzj
open Finset Polynomial
open scoped Classical
abbrev R:=Polynomial (Polynomial ℤ)
abbrev S:=Polynomial R
abbrev Func:=S →+ ℤ
def B:R:=Polynomial.C Polynomial.X
def V:R:=2*B-1-Polynomial.X
def Y₁:S:=1-Polynomial.X
def Y₂:S:=Polynomial.X-Polynomial.X^2*Polynomial.C B
def Y₃:S:=Polynomial.X^2*Polynomial.C B-Polynomial.X^3*Polynomial.C V
def D₁:S:= -Polynomial.X
def D₂:S:=Polynomial.X^2*Polynomial.C (1-B)
def D₃:S:=Polynomial.X^3*Polynomial.C Polynomial.X
def raw(x:Tri):S:=Y₁^x.1*Y₂^x.2.1*Y₃^x.2.2
def sample(x:Tri):S:=Polynomial.C (B^x.2.1*V^x.2.2)*Polynomial.X^wt x
def band(w:ℕ)(F:Func):Prop:= ∀y,w<wt y→F (sample y)=0
theorem fzo{A:Type} [CommRing A](P Q:A)(n:ℕ):
  (P-Q)^n= ∑i∈range (n+1),(fzn n i:A)*P^(n-i)*Q^i:=by
 rw[show P-Q= -Q+P by ring,_root_.add_pow]
 refine sum_congr rfl fun i _=> ?_
 simp only[fzn,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
  Int.cast_natCast,neg_eq_neg_one_mul Q,mul_pow]
 ring
theorem sub_pow(P Q:S)(n:ℕ):
  (P-Q)^n= ∑i∈range (n+1),(fzn n i:S)*P^(n-i)*Q^i:=
 fzo P Q n
theorem fzm(F:Func)(x:Tri):
  F (raw x)=moment x (fun y=>F (sample y)):=by
 rcases x with ⟨a,b,c⟩
 unfold raw Y₁ Y₂ Y₃ moment
 rw[sub_pow,Finset.sum_mul,Finset.sum_mul,map_sum]
 simp_rw [sub_pow (Polynomial.X:S),Finset.mul_sum,Finset.sum_mul,map_sum]
 simp_rw [sub_pow,Finset.mul_sum,map_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun l _=> ?_
 rw[←show ∀(n:ℤ) (P:S),F (n•P)=n*F P by
  intro n P;rw[map_zsmul,zsmul_eq_mul,Int.cast_id]]
 congr 1
 simp only[sample,fzk,wt,zsmul_eq_mul,Int.cast_mul,map_mul,map_pow,pow_add,pow_mul,
  mul_pow,one_pow]
 ring
structure Tag where
 a:ℕ
 b:ℕ
 c:ℕ
 i:ℕ
 j:ℕ
 l:ℕ
 deriving DecidableEq
def Tag.w(z:Tag):=z.a+2*z.b+3*z.c+z.i+2*z.j+3*z.l
def Tag.n(z:Tag):=z.a+z.b+z.c
def Tag.r(z:Tag):=z.i+z.j+z.l
def Tag.p(z:Tag):=z.b+2*z.c+z.i+2*z.j+3*z.l
def Tag.val(z:Tag):S:=Y₁^z.a*Y₂^z.b*Y₃^z.c*D₁^z.i*D₂^z.j*D₃^z.l
def Tag.normal(z:Tag):Prop:=(0<z.a→z.i=0∧z.j=0)∧(0<z.b→z.i≤1)
def Tag.good(z:Tag)(u k:ℕ):Prop:=z.w=u∧z.r≤k∧z.normal
theorem reduce₁:Y₁*D₁=D₂-Y₂:=by
 unfold Y₁ Y₂ D₁ D₂
 rw[map_sub,map_one]
 ring
theorem reduce₂:Y₁*D₂=D₃-Y₂*D₁-Y₃:=by
 unfold Y₁ Y₂ Y₃ D₁ D₂ D₃ V
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
theorem reduce₃:Y₂*D₁^2=D₁*D₃-Y₃*D₁-D₂^2+Y₂*D₂:=by
 unfold Y₂ Y₃ D₁ D₂ D₃ V
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
theorem reduce₀:Y₁-D₁=1:=by
 unfold Y₁ D₁
 ring
theorem fzl(n:ℕ):(-1:ℤ)^n*(-1)^n=1:=by
 rw[←mul_pow];simp
def fzp{A:Type} [Semiring A](n:ℕ):Polynomial A →+ A:=
 (lcoeff A n).toAddMonoidHom
theorem fzq{A:Type} [Semiring A](n:ℕ)(p:Polynomial A):
  fzp n p=p.coeff n:=rfl
end aaa.adI.c2Q.fzj
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.c2Q
open Finset
def j8L:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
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
def j8v(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (j8L u k n v))=(if x=v then 4 else 0))
   else true
  else true
private theorem j8y:j8v 6 0 3 3=true :=Kq
private theorem j8z:j8v 6 1 3 2=true :=Kq
private theorem j8A:j8v 6 2 3 1=true :=Kq
private theorem j8C:j8v 6 3 4 1=true :=Kq
private theorem j8B:j8v 6 2 5 2=true :=Kq
private theorem j8D:j8v 6 4 5 1=true :=Kq
private theorem j8E:j8v 7 0 3 3=true :=Kq
private theorem j8F:j8v 7 1 3 2=true :=Kq
private theorem j8G:j8v 7 2 3 1=true :=Kq
private theorem j8I:j8v 7 3 4 1=true :=Kq
private theorem j8H:j8v 7 2 5 2=true :=Kq
private theorem j8J:j8v 7 4 5 1=true :=Kq
theorem j8w{u k n r:ℕ}(hu:u=6∨u=7)
  (hk:(n=3∧k<3∧r=3-k)∨(n=4∧k=3∧r=1) ∨
   n=5∧((k=2∧r=2)∨k=4∧r=1)):j8v u k n r=true:=by
 rcases hu with rfl|rfl
 · rcases hk with ⟨rfl,hk,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · interval_cases k
     · exact j8y
     · exact j8z
     exact j8A
   · exact j8C
   · exact j8B
   exact j8D
 · rcases hk with ⟨rfl,hk,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · interval_cases k
     · exact j8E
     · exact j8F
     exact j8G
   · exact j8I
   · exact j8H
   exact j8J
theorem j8K{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:j8v u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (j8L u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem c6u[CharP k 2130706433](v:Tri):
  IsUnit (scalar (k:=k) v*4):=by
 obtain⟨s⟩:=aI0 k
 have h2:IsUnit (2:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.A,s.left⟩
 rw[show(4:Polynomial k)=2*2 by norm_num]
 exact(fAn _).mul (h2.mul h2)
theorem c6r(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:aH2 α 0 G=aGg α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→(wt x=u→n≤size x)→moment x f=if x=pos ν then 4 else 0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (β:k)(j:ℕ):
  aGn α^(b+1)∣fAl (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*(scalar (pos ν)*4):=by
 rw[fAp hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(c6p x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[fAm]
 by_cases hk:u≤wt (pos x)+b
 · have he':wt (pos x)=u→n≤size (pos x):=by
    intro h₀
    apply hmin x _ ((c6p _).symm.trans h₀)
    have hx':=mem_support_iff.mp hx
    rw[asp hg hG x ho,h₀,Nat.sub_self,pow_zero,one_mul] at hx'
    exact mem_support_iff.mpr hx'
   rw[hf _ ho hk he']
   split
   next hv=>rw[hv,Int.cast_ofNat,←mul_assoc,sub_self];exact dvd_zero _
   rw[Int.cast_zero,mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:aGn α^(b+1)∣G.coeff x:=by
  rw[asp hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem j8x[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:j8v u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=j8K hu h₀ hn hr
 have h₁:=c6r hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.c2Q
open Finset
def j8d:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 5,0,2,(0,1,1),t=>if t=0 then 20 else if t=1 then 20 else if t=8 then 8 else if t=2 then 8 else if t=9 then 4 else 0
 | 5,0,2,(1,2,0),t=>if t=0 then 20 else if t=1 then 12 else if t=2 then 4 else 0
 | 5,0,2,(2,0,1),t=>if t=0 then 20 else if t=1 then 4 else if t=8 then 4 else 0
 | 5,0,2,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,2,(5,0,0),t=>if t=0 then 4 else 0
 | 5,1,2,(0,1,1),t=>if t=0 then -40 else if t=1 then -16 else if t=8 then -16 else if t=2 then -4 else if t=32 then -16 else if t=9 then -4 else if t=16 then -4 else if t=33 then -4 else 0
 | 5,1,2,(1,2,0),t=>if t=0 then -80 else if t=1 then -40 else if t=8 then -28 else if t=2 then -16 else if t=32 then -28 else if t=9 then -8 else if t=3 then -4 else if t=33 then -8 else 0
 | 5,1,2,(2,0,1),t=>if t=0 then -40 else if t=1 then -16 else if t=8 then -16 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=16 then -4 else 0
 | 5,1,2,(3,1,0),t=>if t=0 then -80 else if t=1 then -32 else if t=8 then -24 else if t=2 then -8 else if t=32 then -24 else if t=9 then -4 else if t=33 then -4 else 0
 | 5,1,2,(5,0,0),t=>if t=0 then -16 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 5,5,2,(0,1,1),t=>if t=40 then 4 else 0
 | 5,5,2,(1,2,0),t=>if t=17 then -4 else 0
 | 5,5,2,(2,0,1),t=>if t=34 then -4 else 0
 | 5,5,2,(3,1,0),t=>if t=11 then 4 else 0
 | 5,5,2,(5,0,0),t=>if t=5 then -4 else 0
 | 5,0,3,(1,2,0),t=>if t=0 then 20 else if t=1 then 12 else if t=2 then 4 else 0
 | 5,0,3,(2,0,1),t=>if t=0 then 20 else if t=1 then 4 else if t=8 then 4 else 0
 | 5,0,3,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,3,(5,0,0),t=>if t=0 then 4 else 0
 | 5,2,3,(1,2,0),t=>if t=0 then 20 else if t=1 then 8 else if t=8 then 12 else if t=32 then 12 else if t=9 then 4 else if t=3 then -4 else if t=16 then 8 else if t=33 then 4 else if t=4 then -4 else 0
 | 5,2,3,(2,0,1),t=>if t=0 then 20 else if t=1 then 16 else if t=8 then 12 else if t=2 then 12 else if t=32 then 12 else if t=9 then 8 else if t=3 then 8 else if t=16 then 4 else if t=33 then 8 else if t=10 then 4 else if t=4 then 4 else 0
 | 5,2,3,(3,1,0),t=>if t=0 then 60 else if t=1 then 32 else if t=8 then 32 else if t=2 then 12 else if t=32 then 32 else if t=9 then 12 else if t=16 then 12 else if t=33 then 12 else if t=4 then -4 else 0
 | 5,2,3,(5,0,0),t=>if t=0 then 24 else if t=1 then 12 else if t=8 then 12 else if t=2 then 4 else if t=32 then 12 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else 0
 | 5,0,4,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,4,(5,0,0),t=>if t=0 then 4 else 0
 | 5,1,4,(3,1,0),t=>if t=0 then -80 else if t=1 then -32 else if t=8 then -24 else if t=2 then -8 else if t=32 then -20 else if t=9 then -4 else 0
 | 5,1,4,(5,0,0),t=>if t=0 then -16 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 5,3,4,(3,1,0),t=>if t=0 then -20 else if t=1 then -16 else if t=8 then -16 else if t=2 then -12 else if t=32 then -16 else if t=9 then -12 else if t=3 then -8 else if t=16 then -12 else if t=33 then -12 else if t=10 then -8 else if t=4 then -4 else 0
 | 5,3,4,(5,0,0),t=>if t=0 then -16 else if t=1 then -12 else if t=8 then -12 else if t=2 then -8 else if t=32 then -12 else if t=9 then -8 else if t=3 then -4 else if t=16 then -8 else if t=33 then -8 else if t=10 then -4 else 0
 | _,_,_,_,_=>0
def j71(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (j8d u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem j73:j71 5 0 2 2=true :=Kq
theorem j76:j71 5 1 2 1=true :=Kq
theorem j8a:j71 5 5 2 0=true :=Kq
theorem j74:j71 5 0 3 3=true :=Kq
theorem j78:j71 5 2 3 1=true :=Kq
theorem j75:j71 5 0 4 4=true :=Kq
theorem j77:j71 5 1 4 2=true :=Kq
theorem j79:j71 5 3 4 1=true :=Kq
theorem j8c{u k n r:ℕ}(hu:u=5)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:j71 u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (j8d u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem j8b[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=5)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:j71 u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=j8c hu h₀ hn hr
 have h₁:=c6r (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
end
