import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.SquarePairCut
import ProximityPrize.SubmissionLower.SquarePairCut
import ProximityPrize.SubmissionLower.SquarePairCut
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.SlopeTrim.TailEight
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
local notation "Coord" => Fin 4
variable{a b w z p q t y i j n g:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{H:MvPolynomial Coord E}
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
def scale(i:Coord):=if i=3 then 4 else if i=2 then 1 else 0

theorem weight_eq(x:Shape):Finsupp.weight scale x=x 2+4*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega

theorem ord_bound(x:Shape):3*Finsupp.weight scale x≤4*Contact.ord x:=by
 rw[weight_eq,Contact.ord_eq]
 omega

theorem width[CharP E 2130706433](hi:Census.idx H=8)
  (hp:pderiv 3 H≠0)(hm:pderiv 2 (pderiv 3 H)=0)
  (ht:Clipped.endWeight H≤1):weightedTotalDegree scale H=4:=by
 refine le_antisymm (Finset.sup_le fun x hx=> ?_) ?_
 · have h:Contact.ord x≤8:=(Koala73.Loom.highest Fin.val H _ hx).trans hi.le
   have h':Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag H _ hx).trans ht
   rw[Clipped.tag_eq] at h'
   rw[Contact.ord_eq] at h
   rw[weight_eq]
   by_contra! hhigh
   have he:x 3=1∧(x 2=1∨x 2=2):=by omega
   obtain⟨y,rfl⟩:=Koala73.Geometry.lower_term (show 0<x 3 by omega)
   simp[Finsupp.single_apply] at he
   obtain⟨z,rfl⟩:=Koala73.Geometry.lower_term (show 0<y 2 by omega)
   have hz:z 3=0∧(z 2=0∨z 2=1):=by
    simp[Finsupp.single_apply] at he
    omega
   have hzero:=congrArg (fun f:MvPolynomial Coord E=>f.coeff z) hm
   have hunit:(z 2:E)+1≠0:=by
    rcases hz.2 with he|he
    · simp[he]
    rw[he,Nat.cast_one,one_add_one_eq_two]
    exact_mod_cast (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
   simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide:(3:Coord)≠2),
    hz.1,add_zero,Nat.cast_zero,zero_add,mul_one] at hzero
   exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
 · obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr hp
   rw[mem_support_iff,coeff_pderiv] at hx
   have hs:x+Finsupp.single 3 1∈H.support:=mem_support_iff.mpr (left_ne_zero_of_mul hx)
   refine le_trans ?_ (Koala73.Loom.highest scale H _ hs)
   rw[weight_eq]
   simp[Finsupp.single_apply]
   omega


def low(w r:ℕ):=(2*r+4-w)/5

def height(w r d:ℕ):=w+5*d-2*r

def primitive(a w r n:ℤ):=
 n*(3*(w+1-2*r)*(2*a+2-w)+(n-1)*(15*a+14-6*w-3*r+5*n))

theorem step(a w r d:ℤ):
  primitive a w r (d+1)-primitive a w r d =
   3*(w+5*d-2*r+1)*(2*a+2-w+d):=by
 unfold primitive
 ring

def dropTerm(z m:ℤ):=m*(3*z*(z+1)+(m-1)*(4*m-5-6*z))
def drop4(z:ℕ):ℤ:=dropTerm z ((z+1)/2:ℕ)

theorem drop4_diff(v:ℕ):
  drop4 v-drop4 (v-2)=3*(v:ℤ)*(v+1):=by
 rcases v with _|_|v
 · decide
 · decide
 rw[show v.succ.succ-2=v by omega]
 unfold drop4 dropTerm
 rw[show(v.succ.succ+1)/2=(v+1)/2+1 by omega]
 push_cast
 ring

theorem sum_drop4(m v:ℕ)(hv:v≤ m+1):
  6*(↑(∑s∈range (m+1),(v-s)):ℤ)=drop4 v-drop4 (v-2):=by
 rw[PairOrder.sum_drop m v hv,PairOrder.drop3_diff,drop4_diff]

def value(a w y q t:ℕ):ℤ:=
 let r:=t-q
 if q≤t∧r≤4*w/3 then
  (primitive a w r (r/4+1:ℕ)-primitive a w r (low w r)) -
   (drop4 (y+2*(r/4)-r)-drop4 (y-r-2))
 else 0

def valid(w y q i j:ℕ):=
 decide ((j≤q∨q≤ i)∧(j≤q+4*w/3+1∨q+4*w/3+1≤ i) ∧
  (j≤q+w/2+1∨q+w/2+1≤ i)∧(j≤q+(y-1)∨q+(y-1)≤ i) ∧
  (j≤q+(2*y-1)∨q+(2*y-1)≤ i))

def edges(w y q:ℕ):=[q,q+4*w/3+1,q+w/2+1,q+(y-1),q+(2*y-1)]

def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>value a w y 0 t-value (a-b) (w-8) (y+g-8) 4 t
 stride:=20
 valid:=fun i j=>valid w y 0 i j && valid (w-8) (y+g-8) 4 i j
 breaks:=PairOrder.sorted (edges w y 0 ++ edges (w-8) (y+g-8) 4)


def mark(c d:ℕ):=c+4*d

def cellCount(a:ℕ)(x:Cell):=a+1-(x.1+x.2.1+x.2.2.1)

theorem cells(hz:w≤z)(hp:w≤p)(hq:q≤t)(f:Cell→ℕ):
  ∑x∈sourceCells w z p mark q t,f x =
  ∑d∈Ico (low w (t-q)) ((t-q)/4+1), ∑s∈range (height w (t-q) d +1),
    f (height w (t-q) d-s,t-q-4*d,d,s):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>(height w (t-q) x.1-x.2,t-q-4*x.1,x.1,x.2))
  (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨d,s⟩ hx
   simp only[mem_sigma,mem_Ico,mem_range,low,height] at hx
   rw[sourceCells_mem]
   simp only[height,mark]
   omega
 · rintro ⟨b,c,d,s⟩ hx
   rw[sourceCells_mem] at hx
   unfold mark at hx
   simp only[mem_sigma,mem_Ico,mem_range,low,height]
   omega
 · rintro ⟨d,s⟩ _
   rfl
 · rintro ⟨b,c,d,s⟩ hx
   rw[sourceCells_mem] at hx
   unfold mark at hx
   simp only[height,Prod.mk.injEq,true_and,and_true]
   omega
 · intro x hx
   rfl

theorem bare(ha:w≤a)(hz:w≤z)(hp:w≤p)(hq:q≤t)(ht:t-q≤4*w/3):
  6*(↑(∑x∈sourceCells w z p mark q t,cellCount a x):ℤ) =
   primitive a w (t-q:ℕ) ((t-q)/4+1:ℕ)-primitive a w (t-q:ℕ) (low w (t-q)):=by
 rw[cells hz hp hq,Nat.cast_sum,mul_sum]
 let r:=t-q
 have hle:low w r≤r/4+1:=by unfold low r;omega
 refine(sum_congr rfl ?_).trans (sum_Ico_sub (fun i=>primitive a w r i) hle)
 intro d hd
 change d∈Ico (low w r) (r/4+1) at hd
 rw[mem_Ico] at hd
 unfold low at hd
 have hh:2*r≤w+5*d:=by omega
 have hdesc:2 * ∑s∈range (height w r d+1),
   cellCount a (height w r d-s,r-4*d,d,s)=(height w r d+1)*(2*a+2-w+d):=by
  rw[←sum_range_reflect]
  refine Swell.descending ?_
  intro j hj
  dsimp only[cellCount,height] at *
  omega
 have he:=congrArg (Nat.cast:ℕ→ℤ) hdesc
 change 6*(↑(∑s∈range (height w r d+1),cellCount a (height w r d-s,r-4*d,d,s)):ℤ) =
  primitive a w r (↑(d+1:ℕ))-primitive a w r d
 rw[Nat.cast_add,Nat.cast_one,step]
 simp only[height,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
  Nat.cast_sub hh,Nat.cast_sub (show w≤2*a+2 by omega)] at he
 unfold height
 linear_combination 3*he

theorem removed(hz:w≤z)(hp:w≤p)(hy:2*y≤w)(hq:q≤t)(ht:t-q≤4*w/3):
  6*(↑(∑x∈sourceCells w z p mark q t,cellLoss y x):ℤ) =
   drop4 (y+2*((t-q)/4)-(t-q))-drop4 (y-(t-q)-2):=by
 rw[cells hz hp hq,Nat.cast_sum,mul_sum]
 let r:=t-q
 have hle:low w r≤r/4+1:=by unfold low r;omega
 have h₀:y+2*low w r-r-2=y-r-2:=by unfold low r;omega
 have h₁:y+2*(r/4+1)-r-2=y+2*(r/4)-r:=by omega
 have h:=sum_Ico_sub (fun d=>drop4 (y+2*d-r-2)) hle
 rw[h₀,h₁] at h
 refine(sum_congr rfl ?_).trans h
 intro d hd
 change d∈Ico (low w r) (r/4+1) at hd
 rw[mem_Ico] at hd
 unfold low at hd
 have hv:y+2*d-r≤height w r d+1:=by unfold height;omega
 have hs (s:ℕ):cellLoss y (height w (t-q) d-s,t-q-4*d,d,s)=y+2*d-r-s:=by
  dsimp only[cellLoss]
  unfold r at *
  omega
 simp only[hs,show y+2*(d+1)-r-2=y+2*d-r by omega]
 exact sum_drop4 _ _ hv


theorem poly{f h:ℕ→ℕ}(hf:LinearOn n f)(hh:LinearOn n h)(a w:ℕ):
  Cubic n (fun k=>primitive a w (f k) (h k)):=by
 have F:=hf.fits
 have G:=hh.fits
 have U:=(fixed ((w:ℤ)+1)).sub ((fixed 2).mul F)
 have V:=fixed (n:=n) (2*(a:ℤ)+2-w)
 have W:=((fixed (15*(a:ℤ)+14-6*w)).sub ((fixed 3).mul F)).add ((fixed 5).mul G)
 exact(G.mul ((((fixed 3).mul U).mul V).add ((G.sub (fixed 1)).mul W))).cubic

theorem polyDrop{f:ℕ→ℕ}(hf:LinearOn n f)
  (hh:LinearOn n (fun k=>(f k+1)/2)):
  Cubic n (fun k=>drop4 (f k)):=by
 have F:=hf.fits
 have G:=hh.fits
 have A:=((fixed 3).mul F).mul (F.add (fixed 1))
 have B:=(((fixed 4).mul G).sub (fixed 5)).sub ((fixed 6).mul F)
 exact(G.mul (A.add ((G.sub (fixed 1)).mul B))).cubic


theorem series(hc:valid w y q i j=true):Series (value a w y q) 20 i j:=by
 intro r hr
 let n:=many (j-i) 20 r
 have reach (k:ℕ) (hk:k<n):i+r+20*k<j:=by
  have:=(within (by decide:0<20) hr).mp hk
  omega
 rw[valid,decide_eq_true_eq] at hc
 obtain⟨he,hw,hb,hx,hy⟩:=hc
 rcases he with he|he
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[value,show ¬q≤ i+r+20*k by omega]
 rcases hw with hw|hw
 case inr=>
  refine Cubic.zero fun k hk=> ?_
  simp[value,show ¬i+r+20*k-q≤4*w/3 by omega]
 let f:=fun k=>i+r+20*k-q
 have hf:LinearOn n f:=by
  refine⟨↑(i+r-q),20,fun k _=> ?_⟩
  dsimp only[f]
  omega
 have hi:LinearOn n (fun k=>f k/4+1):=by
  refine⟨↑((i+r-q)/4+1),5,fun k _=> ?_⟩
  dsimp only[f]
  omega
 have hl:LinearOn n (fun k=>low w (f k)):=by
  rcases hb with hb|hb
  · refine⟨0,0,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[low,f]
    omega
  refine⟨↑(low w (i+r-q)),8,fun k _=> ?_⟩
  dsimp only[low,f]
  omega
 have hm:LinearOn n (fun k=>y+2*(f k/4)-f k):=by
  rcases hy with hy|hy
  · refine⟨↑(y+2*((i+r-q)/4)-(i+r-q)),-10,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have hm':LinearOn n (fun k=>((y+2*(f k/4)-f k)+1)/2):=by
  rcases hy with hy|hy
  · refine⟨↑(((y+2*((i+r-q)/4)-(i+r-q))+1)/2),-5,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have ht:LinearOn n (fun k=>y-f k-2):=by
  rcases hx with hx|hx
  · refine⟨↑(y-(i+r-q)-2),-20,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have ht':LinearOn n (fun k=>((y-f k-2)+1)/2):=by
  rcases hx with hx|hx
  · refine⟨↑(((y-(i+r-q)-2)+1)/2),-10,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine(((poly hf hi a w).sub (poly hf hl a w)).sub
  ((polyDrop hm hm').sub (polyDrop ht ht'))).congr fun k hk=> ?_
 have:=reach k hk
 simp only[value,f,if_pos (show q≤ i+r+20*k∧i+r+20*k-q≤4*w/3 by omega)]


theorem bare_count:(bareRow a w z p scale q t).card =
  ∑x ∈sourceCells w z p mark q t,cellCount a x:=by
 let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧Finsupp.weight scale x+q=t then 1 else 0
 have he:bareRow a w z p scale q t =
   (Contact.entries a w w).filter (fun x=>x 3≤z∧x 2+x 3≤p∧Finsupp.weight scale x+q=t):=by
  ext x
  simp only[bareRow,mem_filter,Hinge.inside,entry,Contact.ord_eq]
  constructor<;>intro h<;>omega
 rw[he,card_filter,sourceCells,sum_filter]
 change ∑x∈Contact.entries a w w,f x=_
 refine sheet_transfer a w _ _ fun b c d s _=> ?_
 simp only[f,weight_eq]
 change (∑_∈range (a+1-(b+c+d)),if d≤z∧c+d≤p∧mark c d+q=t then 1 else 0) =
  if d≤z∧c+d≤p∧mark c d+q=t then a+1-(b+c+d) else 0
 by_cases h:d≤z∧c+d≤p∧mark c d+q=t<;>simp[h]

theorem value_eq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  value a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ scale q t).card:ℤ):=by
 have hm (i j c d:ℕ):Finsupp.weight scale (vec i j c d)=mark c d:=by
  rw[weight_eq]
  rfl
 have hl: ∑x∈sourceCells w z p mark q t,cellLoss y x ≤
   (bareRow a w z p scale q t).card:=by
  rw[←removedRow_eq ha hy hm]
  exact card_le_card (filter_subset ..)
 rw[row_slope_sub ha hy hm,Nat.cast_sub hl,mul_sub]
 dsimp only[value]
 split
 next hc=>rw[bare_count,bare ha hz hp hc.1 hc.2,removed hz hp hY hc.1 hc.2]
 next hc=>
  have he:bareRow a w z p scale q t=∅ := by
   apply eq_empty_of_forall_notMem
   intro x hx
   simp only[bareRow,mem_filter,Hinge.inside,Contact.ord_eq,weight_eq] at hx
   omega
  rw[he,card_empty] at hl ⊢
  rw[Nat.eq_zero_of_le_zero hl]
  simp

theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-8≤a-b)(hy':y+g-8≤a-b-(w-8))(hY':2*(y+g-8)≤w-8)
  (hz':w-8≤z')(hp':w-8≤p')
  (h:∀t,(row ⟨a-b,w-8,z',p',a-b+(w-8)-(y+g-8)⟩ scale 4 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ scale 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-8,z',p',a-b+(w-8)-(y+g-8)⟩ scale 4):=by
 refine⟨Nat.succ_pos 19,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),value_eq ha hy hY hz hp,
    value_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series hj.1).sub (series hj.2)

open Census

theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-8≤a-b)(hy':y+g-8≤a-b-(w-8))(hY':2*(y+g-8)≤w-8)
  (hw:8≤w)(hd:b≤a)(hg:8≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=8)(hZ:Clipped.endWeight H≤8)
  (hP:Bevel.topPair H≤8)(hS:Bevel.topSlope H=b+g)(hT:weightedTotalDegree scale H=4):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) scale 4):=by
 have hm:=row_order (ω:=scale) hp hh hf
 have hs:a+w-y-(b+g)=a-b+(w-8)-(y+g-8):=by omega
 simp only[FrameBounds.residual,hdg,hind,hS,hT,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY'
  (Nat.sub_le_sub_left hZ w) (Nat.sub_le_sub_left hP w) hm

theorem widen_plain{A:FrameBounds}{l:ℕ}:
  roof φ l A scale (t+1)≤Banner.roof φ l A.degree A.index (2*t+1):=by
 refine Banner.palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine Banner.tail_mem.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 refine Banner.strip_mem.mpr ⟨ha,hw,?_⟩
 rw[Banner.tail_eq]
 rw[weight_eq] at ht
 omega

end Aster71.SlopeTrim.TailEight
end
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Koala73.Loom
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {h:Polynomial Φ}{a b i k l n p r s t:ℕ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {A:SlopeTrim.FrameBounds}
local notation "tailEightScale" => SlopeTrim.TailEight.scale
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
theorem tail_cap_eight(hp:h∈SlopeTrim.roof φ r A tailEightScale (n+1)):
  cloud E h≤sheet φ tailEightScale tailEightScale n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 have hv:WeightCap tailEightScale n P:=by
  intro x hx
  obtain⟨_,_,_,_,_,ht⟩:=SlopeTrim.mem_strip.mp (SlopeTrim.mem_box.mp hP x hx)
  exact Nat.le_of_lt_succ ht
 exact⟨P,hv,hv,he⟩

theorem guarded_tail_eight[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*A.degree<p)
  (hm:Multiplicity φ δ l)(hu:6*n<6*l*(k+1))
  (hw:weightedTotalDegree tailEightScale H=4)
  (hh:h≠0)(hr:h∈SlopeTrim.roof φ r A tailEightScale (n+1)):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have hr':=SlopeTrim.TailEight.widen_plain hr
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr' i) (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hc:Cut φ 2 tailEightScale 4:=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp hw.le)
   ((hp H).mpr (dvd_refl _)) hn
 have hc':=hc.width_bound hφ (ribbon_factor hφ hh hf (tail_cap_eight hr) i) (trans_block hx hi)
 change l*copies h f*(1*4)≤4*n at hc'
 have hs:l*(k+1)≤l*copies h f:=Nat.mul_le_mul_left l hk
 rw[Nat.mul_assoc 6] at hu
 omega

end Aster71.Plane
end
noncomputable section
namespace Aster71.SlopeTrim.TailSix
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
local notation "Coord" => Fin 4
variable{a b w z p q t y i j n g:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{H:MvPolynomial Coord E}
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
abbrev scale:=TailOrder.scale

theorem weight_eq(x:Shape):Finsupp.weight scale x=x 2+3*x 3:=TailOrder.weight_eq x
theorem ord_bound(x:Shape):Finsupp.weight scale x≤Contact.ord x:=TailOrder.ord_bound x

theorem width[CharP E 2130706433](hi:Census.idx H=6)
  (hp:pderiv 3 H≠0)(hm:pderiv 2 (pderiv 3 H)=0)
  (ht:Clipped.endWeight H≤1):weightedTotalDegree scale H=3:=by
 refine le_antisymm (Finset.sup_le fun x hx=> ?_) ?_
 · have h:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val H _ hx).trans hi.le
   have h':Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag H _ hx).trans ht
   rw[Clipped.tag_eq] at h'
   rw[Contact.ord_eq] at h
   rw[weight_eq]
   by_contra! hhigh
   have he:x 3=1∧(x 2=1∨x 2=2):=by omega
   obtain⟨y,rfl⟩:=Koala73.Geometry.lower_term (show 0<x 3 by omega)
   simp[Finsupp.single_apply] at he
   obtain⟨z,rfl⟩:=Koala73.Geometry.lower_term (show 0<y 2 by omega)
   have hz:z 3=0∧(z 2=0∨z 2=1):=by
    simp[Finsupp.single_apply] at he
    omega
   have hzero:=congrArg (fun f:MvPolynomial Coord E=>f.coeff z) hm
   have hunit:(z 2:E)+1≠0:=by
    rcases hz.2 with he|he
    · simp[he]
    rw[he,Nat.cast_one,one_add_one_eq_two]
    exact_mod_cast (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
   simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide:(3:Coord)≠2),
    hz.1,add_zero,Nat.cast_zero,zero_add,mul_one] at hzero
   exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
 · obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr hp
   rw[mem_support_iff,coeff_pderiv] at hx
   have hs:x+Finsupp.single 3 1∈H.support:=mem_support_iff.mpr (left_ne_zero_of_mul hx)
   refine le_trans ?_ (Koala73.Loom.highest scale H _ hs)
   rw[weight_eq]
   simp[Finsupp.single_apply]
   omega

def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>TailOrder.value a w y 0 t-TailOrder.value (a-b) (w-6) (y+g-6) 3 t
 stride:=6
 valid:=fun i j=>TailOrder.valid w y 0 i j && TailOrder.valid (w-6) (y+g-6) 3 i j
 breaks:=PairOrder.sorted (TailOrder.edges w y 0 ++ TailOrder.edges (w-6) (y+g-6) 3)

theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hz':w-6≤z')(hp':w-6≤p')
  (h:∀t,(row ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ scale 3 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ scale 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ scale 3):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),TailOrder.value_eq ha hy hY hz hp,
    TailOrder.value_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(TailOrder.series hj.1).sub (TailOrder.series hj.2)

open Census

theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hw:6≤w)(hd:b≤a)(hg:6≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=6)(hZ:Clipped.endWeight H≤6)
  (hP:Bevel.topPair H≤6)(hS:Bevel.topSlope H=b+g)(hT:weightedTotalDegree scale H=3):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) scale 3):=by
 have hm:=row_order (ω:=scale) hp hh hf
 have hs:a+w-y-(b+g)=a-b+(w-6)-(y+g-6):=by omega
 simp only[FrameBounds.residual,hdg,hind,hS,hT,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY'
  (Nat.sub_le_sub_left hZ w) (Nat.sub_le_sub_left hP w) hm

end Aster71.SlopeTrim.TailSix
end
noncomputable section
namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Census Contact Step14 SlopeTrim
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP E 2130706433]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
  {a w b y g l c:ℕ}{xs:Nodes}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
private theorem cost_six_eq(xs:Nodes)(i:ℕ):
  xs.cost 6 6 i=march i 0 xs.origin xs.rest:=by
 unfold Nodes.cost bdr
 rw[show 6*i/(6*radius 6)=i by change 6*i/(6*1)=i;omega]

theorem squareTailSix(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hw:6≤w)(hd:b≤a)(hg:6≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=6)(hZ:Clipped.endWeight H≤6)
  (hP:Bevel.topPair H≤6)(hS:Bevel.topSlope H=b+g)
  (hp':pderiv 3 H≠0)(ht:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)=0)
  (hcheck:xs.test (TailSix.plan a w b y g) w 6 6 c=true):
  SquareReady φ H ⟨a,w,w,w,a+w-y⟩ l c xs:=by
 have hT:=TailSix.width hind hp' hm ht
 have hplan:=TailSix.direct ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hT
 have charge:=Nodes.bound hplan (by decide:0<6) hcheck
 simp_rw [cost_six_eq] at charge
 refine⟨TailSix.scale,w,fun i=>i,?_,?_,?_,?_⟩
 · intro x hx
   exact(TailSix.ord_bound x).trans hx
 · intro i hi
   change i≤ idx H*w/(6*radius (idx H))
   rw[hind]
   change i≤6*w/(6*1)
   omega
 · rw[hT]
   exact charge
 · intro i _ P hP hr
   refine⟨⟨2*i+1,TailOrder.widen_plain hr⟩,?_⟩
   intro _ d₀ δ he hφ hn hδ hs hsmall
   exact Plane.guarded_tail (A:=⟨a,w,w,w,a+w-y⟩) he hφ hn hδ hs hsmall
    (Plane.single φ δ) (show 6*i<6*1*(i+1) by omega) hT hP hr

theorem squareTailSeven(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-7≤a-b)(hy':y+g-7≤a-b-(w-7))(hY':2*(y+g-7)≤w-7)
  (hw:7≤w)(hd:b≤a)(hg:7≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=7)(hZ:Clipped.endWeight H≤7)
  (hP:Bevel.topPair H≤7)(hS:Bevel.topSlope H=b+g)
  (hp':pderiv 3 H≠0)(ht:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)=0)
  (hcheck:xs.test (TailOrder.plan a w b y g) w 6 6 c=true):
  SquareReady φ H ⟨a,w,w,w,a+w-y⟩ l c xs:=by
 have hT:=TailOrder.width hind hp' hm ht
 have hplan:=TailOrder.direct ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hT
 have charge:=Nodes.bound hplan (by decide:0<6) hcheck
 simp_rw [cost_six_eq] at charge
 refine⟨TailOrder.scale,w,fun i=>i,?_,?_,?_,?_⟩
 · intro x hx
   exact(TailOrder.ord_bound x).trans hx
 · intro i hi
   change i≤ idx H*w/(6*radius (idx H))
   rw[hind]
   change i≤7*w/(6*1)
   omega
 · rw[hT]
   exact charge
 · intro i _ P hP hr
   refine⟨⟨2*i+1,TailOrder.widen_plain hr⟩,?_⟩
   intro _ d₀ δ he hφ hn hδ hs hsmall
   exact Plane.guarded_tail (A:=⟨a,w,w,w,a+w-y⟩) he hφ hn hδ hs hsmall
    (Plane.single φ δ) (show 6*i<6*1*(i+1) by omega) hT hP hr

theorem squareTailEight(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-8≤a-b)(hy':y+g-8≤a-b-(w-8))(hY':2*(y+g-8)≤w-8)
  (hw:8≤w)(hd:b≤a)(hg:8≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=8)(hZ:Clipped.endWeight H≤8)
  (hP:Bevel.topPair H≤8)(hS:Bevel.topSlope H=b+g)
  (hp':pderiv 3 H≠0)(ht:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)=0)
  (hcheck:xs.test (TailEight.plan a w b y g) (4*w/3) 6 6 c=true):
  SquareReady φ H ⟨a,w,w,w,a+w-y⟩ l c xs:=by
 have hT:=TailEight.width hind hp' hm ht
 have hplan:=TailEight.direct ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hT
 have charge:=Nodes.bound hplan (by decide:0<6) hcheck
 simp_rw [cost_six_eq] at charge
 refine⟨TailEight.scale,(4*w/3),fun i=>i,?_,?_,?_,?_⟩
 · intro x hx
   change ord x≤w at hx
   have:=TailEight.ord_bound x
   omega
 · intro i hi
   change i≤ idx H*w/(6*radius (idx H))
   rw[hind]
   change i≤8*w/(6*1)
   omega
 · rw[hT]
   exact charge
 · intro i _ P hP hr
   refine⟨⟨2*i+1,TailEight.widen_plain hr⟩,?_⟩
   intro _ d₀ δ he hφ hn hδ hs hsmall
   exact Plane.guarded_tail_eight (A:=⟨a,w,w,w,a+w-y⟩) he hφ hn hδ hs hsmall
    (Plane.single φ δ) (show 6*i<6*1*(i+1) by omega) hT hP hr

end
section
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP E 2130706433]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
  {a w b y g l c u q:ℕ}{xs:Nodes}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem squareMixed(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-u≤a-b)(hy':y+g-u≤a-b-(w-u))(hY':2*(y+g-u)≤w-u)
  (hw:u≤w)(hd:b≤a)(hg:u≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)(hZ:Clipped.endWeight H≤u)
  (hP:Bevel.topPair H≤u)(hS:Bevel.topSlope H=b+g)
  (hu:u=6∨u=7∨u=8)(hT:Banner.width H=q)(hq:0<q)(hqu:q≤u)
  (ht:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hcheck:Fast.test xs (Fast.book a w w b u u q y g) w w 5 u q c=true):
  SquareReady φ H ⟨a,w,w,w,a+w-y⟩ l c xs:=by
 have hplan:=OrdinaryOrder.plain ha hy hY ha' hy' hY' hw hd hp hh hf hdg hind hZ hP hS hT
 have charge:=Fast.bound (Fast.sound_book ha ha' hplan) hq hcheck
 have hwq:weightedTotalDegree Banner.scale H=q:=hT
 refine⟨Banner.scale,w,fun i=>q*i/12,?_,?_,?_,?_⟩
 · exact fun x hx=>(SlopeTrim.plain_ord x).trans hx
 · intro i hi
   change q*i/12≤ idx H*w/(6*radius (idx H))
   rw[hind,show radius u=1 by unfold radius;split<;>omega]
   have:=Nat.mul_le_mul hqu hi
   omega
 · rw[hwq]
   exact charge
 · intro i _ P hP hr
   have hm':=SlopeTrim.widen_plain hr
   refine⟨⟨i+1,hm'⟩,?_⟩
   intro _ d₀ δ he hφ hn hδ hs hsmall
   have hdbl:=Plane.linear_multiplicity he hφ hn hδ ht hm
   have hindex:Banner.width H*i<6*2*(q*i/12+1):=by
    rw[hT]
    omega
   exact Plane.guarded he hφ hn hδ hs hsmall hdbl hindex hP hm'

end
end Aster71.Swell
end
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Census Contact Step14 SlopeTrim
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {mode a w z b u t q y g l c:ℕ}{xs:Nodes}
private def allWidths(u:ℕ)(pay:ℕ→Bool):Bool:=
 (List.range (u-2)).all fun i=>pay (i+3)

private theorem allWidths_use{pay:ℕ→Bool}(h:allWidths u pay=true)
  (hl:3≤q)(hu:q≤u):pay q=true:=by
 unfold allWidths at h
 have e:=List.all_eq_true.mp h (q-3) (List.mem_range.mpr (by omega))
 change pay (q-3+3)=true at e
 rwa[Nat.sub_add_cancel hl] at e

/-- Mode zero charges the actual width, mode one uses the tail weight,
    and mode two uses the mixed derivative to double the multiplicity. -/
def modeCheck(mode a w z b u t y g c:ℕ)(xs:Step14.Nodes):Bool:=
 decide (w≤a∧y≤a-w∧2*y≤w∧y≤2*z∧w-u≤a-b∧y+g-u≤a-b-(w-u) ∧
  2*(y+g-u)≤w-u∧y+g-u≤2*(z-t)∧u≤w∧b≤a) &&
 (if mode=0 then
  allWidths u fun q=>Fast.test xs (Fast.book a w z b u t q y g) w z u t q c
 else
  decide (t=u∧z=w∧u≤y+g∧(u=6∨u=7∨u=8)∧(mode=1∨mode=2)) &&
  (if mode=1 then
   if u=6 then xs.test (TailSix.plan a w b y g) w 6 6 c
   else if u=7 then xs.test (TailOrder.plan a w b y g) w 6 6 c
   else xs.test (TailEight.plan a w b y g) (4*w/3) 6 6 c
  else allWidths u fun q=>Fast.test xs (Fast.book a w w b u u q y g) w w 5 u q c))

theorem modeCheck_zero(hg:g≤u)(h:modeCheck 0 a w z b u t 0 u c xs=true):
  modeCheck 0 a w z b u t 0 g c xs=true:=by
 have ep (q:ℕ):Fast.book a w z b u t q 0 g =
   Fast.book a w z b u t q 0 u:=by
  unfold Fast.book
  simp only[zero_add,Nat.sub_eq_zero_of_le hg,Nat.sub_self]
 rw[modeCheck,if_pos (rfl:(0:ℕ)=0)] at h ⊢
 simpa only[zero_add,Nat.sub_eq_zero_of_le hg,Nat.sub_self,ep] using h

def modeHyp(mode u t w z:ℕ)(H:MvPolynomial Coord E):Prop:=
 if mode=0 then
  (t=u∧z=w∧Clipped.endWeight H≤u∨Clipped.endWeight H=t) ∧
   (u=5→ Clipped.endWeight H≤1∧pderiv 2 (pderiv 3 H)≠0)
 else
  Clipped.endWeight H≤1 ∧
   (if mode=1 then pderiv 2 (pderiv 3 H)=0 else pderiv 2 (pderiv 3 H)≠0)

theorem modeReady[CharP E 2130706433]
  (hcheck:modeCheck mode a w z b u t y g c xs=true)
  (hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)
  (hP:Bevel.topPair H≤u)(hS:Bevel.topSlope H=b+g)
  (hp':pderiv 3 H≠0)(hli:3≤Banner.width H)(hhi:Banner.width H≤u)
  (hm:modeHyp mode u t w z H):
  SquareReady φ H ⟨a,w,z,w,a+w-y⟩ l c xs:=by
 rw[modeCheck,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨ha,hy,hY,hz,ha',hy',hY',hz',hw,hd⟩,hc⟩:=hcheck
 unfold modeHyp at hm
 by_cases h0:mode=0
 · rw[if_pos h0] at hm hc
   have htest:=allWidths_use hc hli hhi
   exact squareOrdinary ha hy hY hz ha' hy' hY' hz' hw hd hp hh hf hdg hind hm.1 hP hS rfl
    hm.2 htest (by omega) hhi
 rw[if_neg h0] at hm hc
 rw[Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨ht₀,hz₀,hg,hu,hmodes⟩,hc⟩:=hc
 subst t
 subst z
 obtain⟨ht,hm⟩:=hm
 have hZ:Clipped.endWeight H≤u:=by omega
 by_cases h1:mode=1
 · rw[if_pos h1] at hm hc
   rcases hu with hu | hu | hu
   · subst hu
     rw[if_pos rfl] at hc
     exact squareTailSix ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hp' ht hm hc
   · subst hu
     rw[if_neg (by decide:¬(7:ℕ)=6),if_pos rfl] at hc
     exact squareTailSeven ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hp' ht hm hc
   · subst hu
     rw[if_neg (by decide:¬(8:ℕ)=6),if_neg (by decide:¬(8:ℕ)=7)] at hc
     exact squareTailEight ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hp' ht hm hc
 rw[if_neg h1] at hm hc
 have htest:=allWidths_use hc hli hhi
 exact squareMixed ha hy hY ha' hy' hY' hw hd hg hp hh hf hdg hind hZ hP hS hu rfl
  (by omega) hhi ht hm htest
end Aster71.Swell
end
