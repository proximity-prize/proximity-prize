import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.FourthMotion107
import ProximityPrize.SubmissionLower.SmoothSeven107
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.SlopeTrim.FiveOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable{a b w z p q t y i j n g:ℕ}

def mark(c d:ℕ):=2*c+3*d

theorem levelSum(m v n:ℕ)(hv:v≤m+1):
  6*(↑(∑i∈range n,∑s∈range (m+1),(v-i-s)):ℤ) =
   PairOrder.drop3 v-PairOrder.drop3 (↑(v-n:ℕ):ℤ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,PairOrder.sum_drop _ _ (by omega),Nat.sub_sub]
  ring

theorem removed(hz:w≤z)(hp:w≤p)(hy:2*y≤w)
  (hq:q≤t)(ht:t-q≤w):
  6*(↑(∑x∈sourceCells w z p mark q t,cellLoss y x):ℤ) =
   PairOrder.drop3 (↑(y-(t-q+1)/2:ℕ):ℤ)-
   PairOrder.drop3 (↑(y-1-2*(t-q)/3:ℕ):ℤ):=by
 let r:=t-q
 have hs:(∑x∈sourceCells w z p mark q t,cellLoss y x) =
   ∑i∈range (num r),∑s∈range (w-r+1),(y-(r+1)/2-i-s):=by
  symm
  rw[←sum_product']
  refine sum_bij' (fun x _=>(w-r-x.2,second r x.1,Swell.third r x.1,x.2))
   (fun x _=>(x.2.2.1/2,x.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,s⟩ hx
    simp only[mem_product,mem_range] at hx
    have he:=parameters hx.1
    rw[sourceCells_mem]
    simp only[mark]
    unfold r at *
    omega
  · rintro ⟨j,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold mark at hx
    simp only[mem_product,mem_range,num,r]
    refine⟨(Nat.le_div_iff_mul_le (by decide:0<6)).mpr ?_,by omega⟩
    have hd:(t-q)%2=d%2:=by omega
    omega
  · rintro ⟨i,s⟩ _
    simp only[Swell.third,Prod.mk.injEq,and_true]
    omega
  · rintro ⟨j,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold mark at hx
    simp only[second,Swell.third,r,Prod.mk.injEq,true_and,and_true]
    omega
  · rintro ⟨i,s⟩ hx
    simp only[mem_product,mem_range] at hx
    have he:=parameters hx.1
    dsimp only[cellLoss]
    unfold Swell.third at he ⊢
    omega
 have hn:y-(r+1)/2-num r=y-1-2*r/3:=by
  have hr:r%2=0∨r%2=1:=by omega
  unfold num
  rcases hr with he|he<;>omega
 rw[hs,levelSum _ _ _ (by unfold r;omega),hn]

def lost(w y q t:ℕ):ℤ:=
 if q≤t∧t-q≤w then
  PairOrder.drop3 (↑(y-(t-q+1)/2:ℕ):ℤ)-PairOrder.drop3 (↑(y-1-2*(t-q)/3:ℕ):ℤ)
 else 0

def value(a w y q t:ℕ):=plainEval a w q t-lost w y q t

theorem value_eq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  value a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ Banner.scale q t).card:ℤ):=by
 have hm (i j c d:ℕ):Finsupp.weight Banner.scale (vec i j c d)=mark c d:=by
  change Banner.tail (vec i j c d)=_
  rw[Banner.tail_eq]
  rfl
 have hb:bareRow a w z p Banner.scale q t=Banner.row a w q t:=by
  apply Finset.ext
  intro x
  rw[bareRow,Banner.row,mem_filter,mem_filter,Hinge.inside,entry,ord_eq,Banner.tail]
  constructor<;>rintro ⟨h,k⟩<;>exact⟨by omega,k⟩
 have hl: ∑x∈sourceCells w z p mark q t,cellLoss y x ≤
   (bareRow a w z p Banner.scale q t).card:=by
  rw[←removedRow_eq ha hy hm]
  exact card_le_card (filter_subset ..)
 rw[value,plainEval_eq ha,←hb,row_slope_sub ha hy hm,Nat.cast_sub hl,mul_sub]
 unfold lost
 split
 next h=>rw[removed hz hp hY h.1 h.2]
 next h=>
  have he:sourceCells w z p mark q t=∅ := by
   apply eq_empty_of_forall_notMem
   rintro ⟨j,c,d,s⟩ hx
   rw[sourceCells_mem] at hx
   unfold mark at hx
   omega
  simp[he]

def valid(w y q i j:ℕ):=
 ordinarySlice w q i j && decide ((j≤q+2*y∨q+2*y≤ i) ∧
  (j≤q+(3*y-2)/2∨q+(3*y-2)/2≤ i))

theorem series(ha:w≤a)(hc:valid w y q i j=true):Series (value a w y q) 6 i j:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hc
 refine(ordinary_eval_series ha hc.1).sub ?_
 intro r hr
 let n:=many (j-i) 6 r
 have reach (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(within (by decide:0<6) hr).mp hk
  omega
 obtain⟨hc,hx,hy⟩:=hc
 rw[ordinarySlice,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[lost,show ¬q≤ i+r+6*k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[lost,show ¬i+r+6*k-q≤w by omega]
 let f:=fun k=>i+r+6*k-q
 have h₁:LinearOn n (fun k=>y-(f k+1)/2):=by
  rcases hx with hx|hx
  · refine⟨↑(y-(i+r-q+1)/2),-3,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have h₂:LinearOn n (fun k=>y-1-2*f k/3):=by
  rcases hy with hy|hy
  · refine⟨↑(y-1-2*(i+r-q)/3),-4,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine((PairOrder.polyDrop h₁).sub (PairOrder.polyDrop h₂)).congr fun k hk=> ?_
 have:=reach k hk
 simp only[lost,f,if_pos (by omega:q≤ i+r+6*k∧i+r+6*k-q≤w)]

def edges(w y q:ℕ):=[q,q+w+1,q+2*y,q+(3*y-2)/2]

def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>value a w y 0 t-value (a-b) (w-5) (y+g-5) 5 t
 stride:=6
 valid:=fun i j=>valid w y 0 i j && valid (w-5) (y+g-5) 5 i j
 breaks:=PairOrder.sorted (edges w y 0 ++ edges (w-5) (y+g-5) 5)

theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-5≤a-b)(hy':y+g-5≤a-b-(w-5))(hY':2*(y+g-5)≤w-5)
  (hz':w-5≤z')(hp':w-5≤p')
  (h:∀t,(row ⟨a-b,w-5,z',p',a-b+(w-5)-(y+g-5)⟩ Banner.scale 5 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ Banner.scale 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-5,z',p',a-b+(w-5)-(y+g-5)⟩ Banner.scale 5):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),value_eq ha hy hY hz hp,
    value_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series ha' hj.2)

end Aster71.SlopeTrim.FiveOrder
end

noncomputable section
namespace Aster71.FourthTrim
open Aster71.Bevel.Tilt Aster71.Bevel.Tilt.Four

open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4

structure FrameBounds where
 degree:ℕ
 index:ℕ
 third:ℕ
 pair:ℕ
 fourth:ℕ
 slope:ℕ

variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:FrameBounds}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}

def FrameBounds.allows(A:FrameBounds)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧Clipped.endWeight F≤A.third ∧
  topPair F≤A.pair∧topTag F≤A.fourth∧topSlope F≤A.slope

def FrameBounds.residual(A:FrameBounds)(H:MvPolynomial Coord E):FrameBounds:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
  A.pair-topPair H,A.fourth-topTag H,A.slope-topSlope H⟩

def FrameBounds.cells(A:FrameBounds):=
 Bevel.Tilt.tiles A.degree A.index A.third A.pair A.fourth A.slope

def strip(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)

def box(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(strip A ω r):Set Shape)

theorem mem_strip:x∈strip A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight Clipped.tag x≤A.third ∧
  Finsupp.weight DoubleCut.tag x≤A.pair∧Finsupp.weight tag4 x≤A.fourth ∧
  Finsupp.weight Bevel.slope x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[strip,mem_filter,FrameBounds.cells,Bevel.Tilt.tiles,mem_filter,Hinge.inside,Clipped.tag_eq,DoubleCut.tag_eq,tag4_eq,ord_eq]
 omega

theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈strip A ω r:=
 mem_restrictSupport_iff E

theorem box_iff(hn:F≠0):
  F∈box E A ω r↔A.allows F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.2.1,
    Finset.sup_le fun x hx=>(mem_strip.mp (h x hx)).2.2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(mem_strip.mp (h x hx)).2.2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs,hL⟩,ht⟩ x hx
 exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
  (highest tag4 F _ hx).trans hs,(highest Bevel.slope F _ hx).trans hL,(highest ω F _ hx).trans_lt ht⟩

theorem box_mono(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩

instance box_finite:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)

theorem box_size(E:Type)[Field E](A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(strip A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _

def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap

instance view_finite:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance

theorem box_product(hh:H≠0)(ha:A.allows H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[box_iff (mul_ne_zero hh he),box_iff he]
 unfold FrameBounds.allows FrameBounds.residual at *
 simp only at *
 unfold idx Clipped.endWeight topPair topTag topSlope at *
 rw[totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
  weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 omega

theorem box_kernel(hp:principal φ H)(hh:H≠0)(ha:A.allows H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(box_product hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩

theorem rank_sum(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(r:ℕ):
  finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (strip A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
  box_size,box_size] at hg
 exact hg

def row(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)

theorem row_split(A:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):
  (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card:=by
 have he:strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega

theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (box_mono E A ω hrs)

theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(A:FrameBounds)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _

def increment(A B:FrameBounds)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card

theorem view_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega

theorem row_order(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=rank_sum (ω:=ω) hp hh ha t
 have h₂:=rank_sum (ω:=ω) hp hh ha (t+1)
 have he:=row_split A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 omega

def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ)(t:ℕ):=
 Banner.palette l (view φ A ω t)

theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  Monotone (roof φ l A ω):=fun _ _ ht=>palette_mono le_rfl (view_mono φ A ω ht)

theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:FrameBounds)(ω:Coord→ℕ):
  roof φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i

instance roof_finite {l:ℕ}:Module.Finite E (roof φ l A ω t):=palette_finite

theorem roof_increment(hp:principal φ H)(hh:H≠0)(ha:A.allows H)(l t:ℕ):
  finrank E (roof φ l A ω (t+1))=finrank E (roof φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]



variable{a w z p R q b u l i j r₀ L₀ Lmax:ℕ}

theorem relax{t:ℕ}:
  roof φ l ⟨a,w,z,p,R,Lmax⟩ Banner.scale t ≤
   FourthMotion.roof φ l ⟨a,w,z,p,R⟩ Banner.scale t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine FourthMotion.mem_box.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,hR,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact FourthMotion.mem_strip.mpr ⟨ha,hw,hz,hp,hR,ht⟩

variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem into_roof{P:Labels k}(φ:MvPolynomial Coord E →ₐ[E] L)
  (hP:P∈Four.shelf k l a w z p R L₀)(hL:L₀≤Lmax):
  Banner.project k φ P∈roof φ l ⟨a,w,z,p,R,Lmax⟩ Banner.scale (w+1):=by
 obtain⟨hd,hf⟩:=Four.in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨hv,hR,hS⟩:=mem_filter.mp (Four.member.mp (hf i) _ hx)
 refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR,hS.trans hL⟩,?_⟩
 have hw:=(Hinge.inside.mp hv).2.1
 change Banner.tail x<w+1
 rw[Banner.tail_eq]
 rw[ord_eq] at hw
 omega
end Aster71.FourthTrim
end

noncomputable section
namespace Aster71.FourthTrim
open Contact Finset MvPolynomial Swell
open scoped Classical
variable{a b w z p R q t y g u r i j:ℕ}

def room(a w z p R y:ℕ):=
 y≤a-w∧2*y≤w∧y≤2*z∧y≤p∧y≤R
instance:Decidable (room a w z p R y):=by unfold room;infer_instance

/-- A removed point satisfies x₂+2x₃ < y, so none of the three extra caps
can exclude it. The ordinary row and the fourth-order row lose the same points. -/
theorem card_balance(hr:room a w z p R y)(q t:ℕ):
  (row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale q t).card+(Banner.row a w q t).card =
   (FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t).card +
   (SlopeTrim.row ⟨a,w,w,w,a+w-y⟩ Banner.scale q t).card:=by
 let keep:=fun x:Shape=>Finsupp.weight Bevel.slope x≤a+w-y
 have h₁:(FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t).filter keep =
   row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale q t:=by
  apply Finset.ext
  intro x
  simp only[FourthMotion.row,FourthMotion.FrameBounds.cells,Bevel.Tilt.physical,row,
   FrameBounds.cells,Bevel.Tilt.tiles,mem_filter,keep]
  tauto
 have h₂:(Banner.row a w q t).filter keep =
   SlopeTrim.row ⟨a,w,w,w,a+w-y⟩ Banner.scale q t:=by
  apply Finset.ext
  intro x
  simp only[Banner.row,SlopeTrim.row,SlopeTrim.FrameBounds.cells,Bevel.tiles,
   mem_filter]
  constructor
  · rintro ⟨⟨hx,ht⟩,hk⟩
    obtain⟨ha,hw,hz⟩:=Contact.entry.mp hx
    refine⟨⟨Hinge.inside.mpr ⟨ha,hw,hz,?_⟩,hk⟩,ht⟩
    rw[ord_eq] at hw
    omega
  · rintro ⟨⟨hx,hk⟩,ht⟩
    obtain⟨ha,hw,hz,_⟩:=Hinge.inside.mp hx
    exact⟨⟨Contact.entry.mpr ⟨ha,hw,hz⟩,ht⟩,hk⟩
 have h₃:(FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t).filter (fun x=> ¬keep x) =
   (Banner.row a w q t).filter (fun x=> ¬keep x):=by
  apply Finset.ext
  intro x
  simp only[FourthMotion.row,FourthMotion.FrameBounds.cells,Bevel.Tilt.physical,
   Banner.row,mem_filter]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,ht⟩,hk⟩
    obtain⟨ha,hw,_,_⟩:=Hinge.inside.mp hx
    refine⟨⟨Contact.entry.mpr ⟨ha,hw,?_⟩,ht⟩,hk⟩
    rw[ord_eq] at hw
    omega
  · rintro ⟨⟨hx,ht⟩,hk⟩
    obtain⟨ha,hw,_⟩:=Contact.entry.mp hx
    have hk':¬Finsupp.weight Bevel.slope x≤a+w-y:=hk
    rw[Bevel.slope_eq] at hk'
    have hw':=hw
    rw[ord_eq] at hw'
    have hbound:x 2+2*x 3<y:=by omega
    unfold room at hr
    refine⟨⟨⟨Hinge.inside.mpr ⟨ha,hw,?_,?_⟩,?_⟩,ht⟩,hk⟩<;>omega
 have h₄:=Finset.card_filter_add_card_filter_not
  (s:=FourthMotion.row ⟨a,w,z,p,R⟩ Banner.scale q t) keep
 have h₅:=Finset.card_filter_add_card_filter_not (s:=Banner.row a w q t) keep
 rw[h₁,h₃] at h₄
 rw[h₂] at h₅
 omega

def rate(a w z p R y q t:ℕ):ℤ:=
 FourthMotion.rate6 a w z p R q t-(plainEval a w q t-SlopeTrim.FiveOrder.value a w y q t)

theorem rate_eq(ha:w≤a)(hr:room a w z p R y)(q t:ℕ):
  rate a w z p R y q t =
   6*((row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale q t).card:ℤ):=by
 have hh:=card_balance hr q t
 rw[rate,FourthMotion.rate6,←FourthMotion.row_eq ha,plainEval_eq ha,
  SlopeTrim.FiveOrder.value_eq ha hr.1 hr.2.1 le_rfl le_rfl]
 omega

def valid(w z p R y q i j:ℕ):=
 FourthMotion.gate z p R q i j && SlopeTrim.FiveOrder.valid w y q i j

theorem series(ha:FourthMotion.zone a w z p R)(hc:valid w z p R y q i j=true):
  Series (rate a w z p R y q) 6 i j:=by
 rw[valid,Bool.and_eq_true] at hc
 have h₀:=hc.2
 rw[SlopeTrim.FiveOrder.valid,Bool.and_eq_true] at h₀
 exact(FourthMotion.phase ha hc.1).sub ((ordinary_eval_series ha.1 h₀.1).sub
  (SlopeTrim.FiveOrder.series ha.1 hc.2))

def edges(w z p R y q:ℕ):=
 FourthMotion.edges z p R q ++ SlopeTrim.FiveOrder.edges w y q

def plan(a w z p R b u r q y g:ℕ):RowPlan where
 eval:=fun t=>rate a w z p R y 0 t-rate (a-b) (w-u) (z-2) (p-r) (R-4) (y+g-u) q t
 stride:=6
 valid:=fun i j=>valid w z p R y 0 i j && valid (w-u) (z-2) (p-r) (R-4) (y+g-u) q i j
 breaks:=SlopeTrim.PairOrder.sorted (edges w z p R y 0 ++ edges (w-u) (z-2) (p-r) (R-4) (y+g-u) q)

theorem sound(ha:FourthMotion.zone a w z p R)
  (hb:FourthMotion.zone (a-b) (w-u) (z-2) (p-r) (R-4))
  (hr:room a w z p R y)(hr':room (a-b) (w-u) (z-2) (p-r) (R-4) (y+g-u))
  (h:∀t,(row ⟨a-b,w-u,z-2,p-r,R-4,a-b+(w-u)-(y+g-u)⟩ Banner.scale q t).card ≤
   (row ⟨a,w,z,p,R,a+w-y⟩ Banner.scale 0 t).card):
  (plan a w z p R b u r q y g).Sound
   (increment ⟨a,w,z,p,R,a+w-y⟩ ⟨a-b,w-u,z-2,p-r,R-4,a-b+(w-u)-(y+g-u)⟩ Banner.scale q):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),rate_eq ha.1 hr,rate_eq hb.1 hr',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series hb hj.2)
end Aster71.FourthTrim
end

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
variable{a b w z p r u i j t l y g d c q v χ:ℕ}

structure Nodes where
 origin:ℕ
 rest:List Node

def Nodes.cost(n:Nodes)(v q t:ℕ):=bdr v q 0 n.origin n.rest t

def Nodes.test(n:Nodes)(P:RowPlan)(w v q c:ℕ):=
 match P.scaled w v q 0 0 n.origin n.rest with
 | some x=>decide (x≤c)
 | none=>false

theorem Nodes.bound{n:Nodes}{P:RowPlan}{f:ℕ→ℕ}
  (h:P.Sound f)(hq:0<q)(hc:n.test P w v q c=true):
  ∑t∈range (w+1),f t*n.cost v q t≤c:=by
 unfold test at hc
 split at hc
 · rename_i x hx
   rw[decide_eq_true_eq] at hc
   rw[range_eq_Ico]
   exact(RowPlan.scaled_sound h (Nat.zero_le _) hq hx).trans hc
 contradiction

theorem Nodes.double_bound{n:Nodes}{P:RowPlan}{f:ℕ→ℕ}
  (h:P.Sound (fun t=>2*f t))(hq:0<q)(hc:n.test P w v q (2*c)=true):
  ∑t∈range (w+1),f t*n.cost v q t≤c:=by
 have hh:=bound h hq hc
 simp_rw [mul_assoc,←mul_sum] at hh
 omega

structure Info where
 b:ℕ
 u:ℕ
 r:ℕ
 family:ℕ
 gap:ℕ
 parity:ℕ

def Info.lane(k:Info):=if k.gap=2 then 30 else 31
def Info.quick(k:Info):=decide (k.u=6∧8≤k.b∧k.b≤17)
def Info.prefix(k:Info)(g:ℕ)(rapid m:Bool):Affine.Scheme:=
 ((if k.gap=2 then (if g=3 then 24 else 20) else 10,k.r,if rapid=true∧k.r=2 then m else false),rapid)

structure Sheet where
 a:ℕ
 w:ℕ
 z:ℕ
 p:ℕ
 R:ℕ
 l:ℕ
 d:ℕ
 c:ℕ
 alt:ℕ
 cut:ℕ
 fast:Nodes
 slow:Nodes

variable{k:Info}{s:Sheet}{n:Nodes}{σ:Affine.Scheme}

def Sheet.quadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 Affine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.quadPrice(s:Sheet)(k:Info)(n:Nodes)(v q:ℕ):=
 n.test (FourthMotion.plan s.a s.w s.z s.p s.R k.b k.u k.r q) s.w v q s.c

instance {a w z p R:ℕ}:Decidable (FourthMotion.zone a w z p R):=by unfold FourthMotion.zone;infer_instance

def Sheet.quadVisit(s:Sheet)(k:Info)(g:ℕ)(n:Nodes)(v q:ℕ):=
 if s.cut=0 then s.quadPrice k n v q else
  decide (FourthTrim.room s.a s.w s.z s.p s.R s.cut ∧
   FourthTrim.room (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4) (s.cut+g-k.u) ∧
   k.u≤ s.cut+g) &&
  n.test (FourthTrim.plan s.a s.w s.z s.p s.R k.b k.u k.r q s.cut g) s.w v q s.c

def Sheet.quadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.quadPage k (k.prefix g true false) s.fast && s.quadPage k (k.prefix g true true) s.fast &&
  s.quadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.quadPage k (Affine.lane k.lane) s.fast)

def Info.seven(k:Info)(rapid:Bool):Affine.Scheme:=
 ((if k.gap=2 then 20 else 10,4,true),rapid)

def Sheet.quadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.quadPage k (Affine.lane k.lane) s.fast &&
 s.quadPage k (k.seven true) s.slow &&
 s.quadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.quad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.quadSeven k else s.quadBase k g

def Sheet.linearPage(s:Sheet)(k:Info):=
 Affine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.paired(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let b:=k.b
 let y:=s.cut
 decide (k.r=2∧s.z=w∧s.p=w∧y≤a-w∧2*y≤w ∧
  y+g-6≤a-b-(w-6)∧2*(y+g-6)≤w-6∧6≤y+g) &&
 s.fast.test (SlopeTrim.PairOrder.plan a w b y g) w 6 6 s.c

def Sheet.bare(s:Sheet)(k:Info):=
 decide (SlopeTrim.Bare.zone s.a s.w s.z s.p ∧
  SlopeTrim.Bare.zone (s.a-k.b) (s.w-6) (s.z-1) (s.p-k.r)) &&
 s.fast.test (SlopeTrim.Bare.plan s.a s.w s.z s.p k.b k.r) s.w 5 9 (2*s.c)

def Sheet.line(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.linearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def simpleGross(b u a w:ℕ):=
 let v:=u-2
 let h:=if u=5 then 88630 else rate b u
 h^2*v*((6*u*a+6*w*b)*v+12*u*w*(b-1)-11*u*w*v)

def simplePermit(b u a w z:ℕ):=
 simpleGross b u a w≤gross b u z 0∧simpleGross b u (b-1) (u-2)≤gross b u (b-1) (u-2)
instance:Decidable (simplePermit b u a w z):=by unfold simplePermit;infer_instance

def simpleIndex(χ b u:ℕ):=if χ=30∧b≤15 then 5 else u

def Sheet.simple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 5 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)

def Sheet.test(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.quad k g else if k.family=1 then s.line k g else s.simple k g

end Aster71.Step14
end
end
section
set_option linter.unusedSectionVars false
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}

variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}

open Koala73.Protocol
open Layers Census

variable{ι:Coord}{ν:Coord →₀ ℕ}

variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}

variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}

open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


open Aster71.Step14
def steadyRate(b u:ℕ):=if u=5 then 88630 else rate b u
theorem steadyPrice{s t:ℕ}(hp:core b u₁)(hv:u₁-2≤b-1)(hx:Tile B₁ (b-1) (u₁-2))
  (hg:simpleGross b u₁ a w≤gross b u₁ s t):
  ticket B₁ 6 b u₁ ((steadyRate b u₁:ℚ)^2) a w≤price b u₁ s t:=by
 have h:11*u₁*w*(u₁-2)≤(6*u₁*a+6*w*b)*(u₁-2)+12*u₁*w*(b-1):=by
  refine(Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 have hx':(simpleGross b u₁ a w:ℚ)=36*ticket B₁ 6 b u₁ ((steadyRate b u₁:ℚ)^2) a w:=by
  unfold simpleGross steadyRate
  dsimp only
  rw[Nat.cast_mul,Nat.cast_sub h]
  unfold ticket Aster71.Layers.charge
  rw[hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring
 have hy:=gross_identity (bounds hp).2.2.2.2.2.1.le s t
 have hh:(simpleGross b u₁ a w:ℚ)≤gross b u₁ s t:=by exact_mod_cast hg
 linarith only[hx',hy,hh]
theorem regularFive(h: Full family J H b u₁ I₀)(g: Concrete k₀ family J)
    (hn: income b u₁<I₀.card)(hx: floorCash u₁≤cash b u₁)
    (hp: core b u₁)(hR: ShortEq k₀ H)
    (hu: u₁=5)(hb₀: b=15)(htop: Clipped.endWeight H≤ 1)
    (hφ: Banner.principal φ H)(hf: Fractions φ.toRingHom):
    ∃(B₁: Box Coord) (v₀: K→ Scale Φ),Tile B₁ ((b-1)) 3 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117624/6):= by
  subst u₁
  have hs: clearSet H J I₀⊆I₀:= filter_subset _ _
  have ht:= (clear_price h g hn hx).2
  have hh:= h.restrict hs (card_pos.mp (by have:= ht.1;omega))
  have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:= fun z hz=>(mem_filter.mp hz).2
  obtain⟨B,hB⟩:= tile (by decide: 0 < 3) (show 3 < (b-1) by omega)
  have hb: b≤ 28:= by unfold core narrow at hp;omega
  have hN: (b-1)≤ 54:= by omega
  have hv: 3≤ (b-1):= by omega
  have hj:= g.jets.sub hh.inside (le_refl 3)
  rw[g.base_eq] at hj
  have high: 90000000000000000≤ (clearSet H J I₀).card:= by
    have hc:= (clear_price h g hn hx).1
    have hi: 1000000*(cash b 5+18) < (clearSet H J I₀).card:= by exact_mod_cast hc
    change 90000000000≤ cash b 5 at hx
    omega
  have hz:= hj.steadyFive g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb hb₀ (by omega) le_rfl hv hN
  have hrate: freshRate 25 48≤ steadyRate b 5:= by
    exact le_rfl
  have hcost: ((freshRate 25 48:ℚ)^2/(6:ℚ)^2)≤ (steadyRate b 5:ℚ)^2/(6:ℚ)^2:= by
    gcongr
  have hT: B.Scene H (clearSet H J I₀) J (fun _=>1) ((steadyRate b 5:ℚ)^2/(6:ℚ)^2)
      (117624/(6:ℚ)):=
    ⟨hh.prime,hB.toStandard,(fun z hz=>by rw[thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearFiveSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have: 0<steadyRate b 5:= by exact(by decide: 0 < 88630)
         positivity,by positivity⟩
  obtain⟨v,hv⟩:= has_setting (A₀:=((steadyRate b 5:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
  exact⟨B,v,hB,hv⟩

theorem regularSeven(h: Full family J H b u₁ I₀)(g: Concrete k₀ family J)
    (hn: income b u₁<I₀.card)(hx: floorCash u₁≤cash b u₁)
    (hp: core b u₁)(hR: ShortEq k₀ H)
    (hu: u₁=7)(hb₀: 14≤b)(hb₁: b≤17)(htop: Clipped.endWeight H≤ 1)
    (hφ: Banner.principal φ H)(hf: Fractions φ.toRingHom):
    ∃(B₁: Box Coord) (v₀: K→ Scale Φ),Tile B₁ ((b-1)) 5 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117624/6):= by
  subst u₁
  have hs: clearSet H J I₀⊆I₀:= filter_subset _ _
  have ht:= (clear_price h g hn hx).2
  have hh:= h.restrict hs (card_pos.mp (by have:= ht.1;omega))
  have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:= fun z hz=>(mem_filter.mp hz).2
  obtain⟨B,hB⟩:= tile (by decide: 0 < 5) (show 5 < (b-1) by omega)
  have hb: b≤ 28:= by unfold core narrow at hp;omega
  have hN: (b-1)≤ 54:= by omega
  have hv: 5≤ (b-1):= by omega
  have hj:= g.jets.sub hh.inside (le_refl 3)
  rw[g.base_eq] at hj
  have high: 90000000000000000≤ (clearSet H J I₀).card:= by
    have hc:= (clear_price h g hn hx).1
    have hi: 1000000*(cash b 7+18) < (clearSet H J I₀).card:= by exact_mod_cast hc
    change 90000000000≤ cash b 7 at hx
    omega
  have hz:= hj.steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate: freshRate b ((b-1))≤ steadyRate b 7:= by
    interval_cases b<;>decide
  have hcost: ((freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2)≤ (steadyRate b 7:ℚ)^2/(6:ℚ)^2:= by
    gcongr
  have hT: B.Scene H (clearSet H J I₀) J (fun _=>1) ((steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117624/(6:ℚ)):=
    ⟨hh.prime,hB.toStandard,(fun z hz=>by rw[thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have: 0<steadyRate b 7:= by interval_cases b<;>decide
         positivity,by positivity⟩
  obtain⟨v,hv⟩:= has_setting (A₀:=((steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
  exact⟨B,v,hB,hv⟩


theorem steadyRegular(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hR:ShortEq k₀ H)
  (hu:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))(htop:Clipped.endWeight H≤1)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117624/6):=by
 rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
 · exact regularFive h g hn hx hp hR rfl hb htop hφ hf
 exact regularSeven h g hn hx hp hR rfl hb hb' htop hφ hf
end Aster71.Swell
end
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
def Affine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (Affine.Offer (Affine.lane χ) b u a 0 l e k y∨Affine.OfferF (Affine.lane χ) b u a 0 l e k y)

theorem Affine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:Affine.lineChain χ b u a w l e 0 i xs=true):
  Affine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=Affine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)

theorem selectSExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr


theorem selectSFExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold sharpened
 gcongr


theorem rejectSExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤980)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell
end
