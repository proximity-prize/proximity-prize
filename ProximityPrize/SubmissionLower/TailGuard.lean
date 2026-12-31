import ProximityPrize.SubmissionLower.SimpleGuard107
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim.TailOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
local notation "Coord" => Fin 4
variable{a b w z p q t y i j n g:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{H:MvPolynomial Coord E}
set_option maxHeartbeats 3800000
def scale(i:Coord):=if i=3 then 3 else if i=2 then 1 else 0

theorem weight_eq(x:Shape):Finsupp.weight scale x=x 2+3*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega

theorem ord_bound(x:Shape):Finsupp.weight scale x≤Contact.ord x:=by
 rw[weight_eq,Contact.ord_eq]
 omega

theorem width[CharP E 2130706433](hi:Census.idx H=7)
  (hp:pderiv 3 H≠0)(hm:pderiv 2 (pderiv 3 H)=0)
  (ht:Clipped.endWeight H≤1):weightedTotalDegree scale H=3:=by
 refine le_antisymm (Finset.sup_le fun x hx=> ?_) ?_
 · have h:Contact.ord x≤7:=(Koala73.Loom.highest Fin.val H _ hx).trans hi.le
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

def low(w r:ℕ):=(2*r+2-w)/3

def height(w r d:ℕ):=w+3*d-2*r

/-- Summing six times the bare cardinality over d telescopes. -/
def primitive(a w r n:ℤ):=
 3*n*((w+1-2*r)*(2*a+2-w)+(n-1)*(3*a+3-w-r+n))

theorem step(a w r d:ℤ):
  primitive a w r (d+1)-primitive a w r d =
   3*(w+3*d-2*r+1)*(2*a+2-w+d):=by
 unfold primitive
 ring

def value(a w y q t:ℕ):ℤ:=
 let r:=t-q
 if q≤t∧r≤w then
  (primitive a w r (r/3+1:ℕ)-primitive a w r (low w r)) -
   (PairOrder.drop3 (↑(y+r/3-r:ℕ):ℤ)-PairOrder.drop3 (↑(y-r-1:ℕ):ℤ))
 else 0

def valid(w y q i j:ℕ):=
 decide ((j≤q∨q≤ i)∧(j≤q+w+1∨q+w+1≤ i) ∧
  (j≤q+w/2+1∨q+w/2+1≤ i)∧(j≤q+y∨q+y≤ i) ∧
  (j≤q+3*y/2+1∨q+3*y/2+1≤ i))

def edges(w y q:ℕ):=[q,q+w+1,q+w/2+1,q+y,q+3*y/2+1]

def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>value a w y 0 t-value (a-b) (w-7) (y+g-7) 3 t
 stride:=6
 valid:=fun i j=>valid w y 0 i j && valid (w-7) (y+g-7) 3 i j
 breaks:=PairOrder.sorted (edges w y 0 ++ edges (w-7) (y+g-7) 3)

def mark(c d:ℕ):=c+3*d

def cellCount(a:ℕ)(x:Cell):=a+1-(x.1+x.2.1+x.2.2.1)

theorem cells(hz:w≤z)(hp:w≤p)(hq:q≤t)(f:Cell→ℕ):
  ∑x∈sourceCells w z p mark q t,f x =
  ∑d∈Ico (low w (t-q)) ((t-q)/3+1), ∑s∈range (height w (t-q) d +1),
    f (height w (t-q) d-s,t-q-3*d,d,s):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>(height w (t-q) x.1-x.2,t-q-3*x.1,x.1,x.2))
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

theorem bare(ha:w≤a)(hz:w≤z)(hp:w≤p)(hq:q≤t)(ht:t-q≤w):
  6*(↑(∑x∈sourceCells w z p mark q t,cellCount a x):ℤ) =
   primitive a w (t-q:ℕ) ((t-q)/3+1:ℕ)-primitive a w (t-q:ℕ) (low w (t-q)):=by
 rw[cells hz hp hq,Nat.cast_sum,mul_sum]
 let r:=t-q
 have hle:low w r≤r/3+1:=by unfold low r;omega
 refine(sum_congr rfl ?_).trans (sum_Ico_sub (fun i=>primitive a w r i) hle)
 intro d hd
 change d∈Ico (low w r) (r/3+1) at hd
 rw[mem_Ico] at hd
 unfold low at hd
 have hh:2*r≤w+3*d:=by omega
 have hdesc:2 * ∑s∈range (height w r d+1),
   cellCount a (height w r d-s,r-3*d,d,s)=(height w r d+1)*(2*a+2-w+d):=by
  rw[←sum_range_reflect]
  refine Swell.descending ?_
  intro j hj
  dsimp only[cellCount,height] at *
  omega
 have he:=congrArg (Nat.cast:ℕ→ℤ) hdesc
 change 6*(↑(∑s∈range (height w r d+1),cellCount a (height w r d-s,r-3*d,d,s)):ℤ) =
  primitive a w r (↑(d+1:ℕ))-primitive a w r d
 rw[Nat.cast_add,Nat.cast_one,step]
 simp only[height,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
  Nat.cast_sub hh,Nat.cast_sub (show w≤2*a+2 by omega)] at he
 unfold height
 linear_combination 3*he

theorem removed(hz:w≤z)(hp:w≤p)(hy:2*y≤w)(hq:q≤t)(ht:t-q≤w):
  6*(↑(∑x∈sourceCells w z p mark q t,cellLoss y x):ℤ) =
   PairOrder.drop3 (↑(y+(t-q)/3-(t-q):ℕ):ℤ)-PairOrder.drop3 (↑(y-(t-q)-1:ℕ):ℤ):=by
 rw[cells hz hp hq,Nat.cast_sum,mul_sum]
 let r:=t-q
 have hle:low w r≤r/3+1:=by unfold low r;omega
 have h₀:y+low w r-r-1=y-r-1:=by unfold low r;omega
 have h₁:y+(r/3+1)-r-1=y+r/3-r:=by omega
 have h:=sum_Ico_sub (fun d=>PairOrder.drop3 (↑(y+d-r-1:ℕ):ℤ)) hle
 rw[h₀,h₁] at h
 refine(sum_congr rfl ?_).trans h
 intro d hd
 change d∈Ico (low w r) (r/3+1) at hd
 rw[mem_Ico] at hd
 unfold low at hd
 have hv:y+d-r≤height w r d+1:=by unfold height;omega
 have hs (s:ℕ):cellLoss y (height w (t-q) d-s,t-q-3*d,d,s)=y+d-r-s:=by
  dsimp only[cellLoss]
  unfold r at *
  omega
 simp only[hs,show y+(d+1)-r-1=y+d-r by omega]
 exact PairOrder.sum_drop _ _ hv

theorem poly{f h:ℕ→ℕ}(hf:LinearOn n f)(hh:LinearOn n h)(a w:ℕ):
  Cubic n (fun k=>primitive a w (f k) (h k)):=by
 have F:=hf.fits
 have G:=hh.fits
 have U:=(fixed ((w:ℤ)+1)).sub ((fixed 2).mul F)
 have V:=fixed (n:=n) (2*(a:ℤ)+2-w)
 have W:=((fixed (3*(a:ℤ)+3-w)).sub F).add G
 exact(((fixed 3).mul G).mul ((U.mul V).add ((G.sub (fixed 1)).mul W))).cubic

theorem series(hc:valid w y q i j=true):Series (value a w y q) 6 i j:=by
 intro r hr
 let n:=many (j-i) 6 r
 have reach (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(within (by decide:0<6) hr).mp hk
  omega
 rw[valid,decide_eq_true_eq] at hc
 obtain⟨he,hw,hb,hx,hy⟩:=hc
 rcases he with he|he
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[value,show ¬q≤ i+r+6*k by omega]
 rcases hw with hw|hw
 case inr=>
  refine Cubic.zero fun k hk=> ?_
  simp[value,show ¬i+r+6*k-q≤w by omega]
 let f:=fun k=>i+r+6*k-q
 have hf:LinearOn n f:=by
  refine⟨↑(i+r-q),6,fun k _=> ?_⟩
  dsimp only[f]
  omega
 have hi:LinearOn n (fun k=>f k/3+1):=by
  refine⟨↑((i+r-q)/3+1),2,fun k _=> ?_⟩
  dsimp only[f]
  omega
 have hl:LinearOn n (fun k=>low w (f k)):=by
  rcases hb with hb|hb
  · refine⟨0,0,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[low,f]
    omega
  refine⟨↑(low w (i+r-q)),4,fun k _=> ?_⟩
  dsimp only[low,f]
  omega
 have hm:LinearOn n (fun k=>y+f k/3-f k):=by
  rcases hy with hy|hy
  · refine⟨↑(y+(i+r-q)/3-(i+r-q)),-4,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have ht:LinearOn n (fun k=>y-f k-1):=by
  rcases hx with hx|hx
  · refine⟨↑(y-(i+r-q)-1),-6,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine(((poly hf hi a w).sub (poly hf hl a w)).sub
  ((PairOrder.polyDrop hm).sub (PairOrder.polyDrop ht))).congr fun k hk=> ?_
 have:=reach k hk
 simp only[value,f,if_pos (show q≤ i+r+6*k∧i+r+6*k-q≤w by omega)]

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
  (ha':w-7≤a-b)(hy':y+g-7≤a-b-(w-7))(hY':2*(y+g-7)≤w-7)
  (hz':w-7≤z')(hp':w-7≤p')
  (h:∀t,(row ⟨a-b,w-7,z',p',a-b+(w-7)-(y+g-7)⟩ scale 3 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ scale 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-7,z',p',a-b+(w-7)-(y+g-7)⟩ scale 3):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),value_eq ha hy hY hz hp,
    value_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series hj.1).sub (series hj.2)

open Census

theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-7≤a-b)(hy':y+g-7≤a-b-(w-7))(hY':2*(y+g-7)≤w-7)
  (hw:7≤w)(hd:b≤a)(hg:7≤y+g)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=7)(hZ:Clipped.endWeight H≤7)
  (hP:Bevel.topPair H≤7)(hS:Bevel.topSlope H=b+g)(hT:weightedTotalDegree scale H=3):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) scale 3):=by
 have hm:=row_order (ω:=scale) hp hh hf
 have hs:a+w-y-(b+g)=a-b+(w-7)-(y+g-7):=by omega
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

end Aster71.SlopeTrim.TailOrder
end
set_option maxHeartbeats 3200000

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
local notation "tailScale" => SlopeTrim.TailOrder.scale
theorem tail_cap(hp:h∈SlopeTrim.roof φ r A tailScale (n+1)):
  cloud E h≤sheet φ tailScale tailScale n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 have hv:WeightCap tailScale n P:=by
  intro x hx
  obtain⟨_,_,_,_,_,ht⟩:=SlopeTrim.mem_strip.mp (SlopeTrim.mem_box.mp hP x hx)
  exact Nat.le_of_lt_succ ht
 exact⟨P,hv,hv,he⟩

theorem guarded_tail[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*A.degree<p)
  (hm:Multiplicity φ δ l)(hu:6*n<6*l*(k+1))
  (hw:weightedTotalDegree tailScale H=3)
  (hh:h≠0)(hr:h∈SlopeTrim.roof φ r A tailScale (n+1)):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have hr':=SlopeTrim.TailOrder.widen_plain hr
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr' i) (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hc:Cut φ 2 tailScale 3:=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp hw.le)
   ((hp H).mpr (dvd_refl _)) hn
 have hc':=hc.width_bound hφ (ribbon_factor hφ hh hf (tail_cap hr) i) (trans_block hx hi)
 change l*copies h f*(1*3)≤3*n at hc'
 have hs:l*(k+1)≤l*copies h f:=Nat.mul_le_mul_left l hk
 rw[Nat.mul_assoc 6] at hu
 omega

end Aster71.Plane
end
