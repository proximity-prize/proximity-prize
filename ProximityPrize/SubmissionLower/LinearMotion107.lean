import ProximityPrize.SubmissionLower.SlopeGeometry
import ProximityPrize.SubmissionLower.BevelRate
import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim.PairOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
variable{a b w z p q t y i j n g l:ℕ}
def drop3(i:ℤ):=i*(i+1)*(i+2)
theorem drop3_diff(v:ℕ):
  drop3 (v:ℤ)-drop3 (↑(v-1:ℕ):ℤ)=3*(v:ℤ)*(v+1):=by
 cases v<;>simp only[drop3,Nat.succ_sub_one]<;>push_cast<;>ring
theorem sum_drop(m v:ℕ)(hv:v≤ m+1):
  6*(↑(∑s∈range (m+1),(v-s)):ℤ)=drop3 v-drop3 (↑(v-1:ℕ):ℤ):=by
 rw[drop3_diff]
 have h:=twice_omit m v
 rw[min_eq_right hv] at h
 have hs:=sum_range_reflect (fun i=>v-i) (m+1)
 simp only[Nat.add_sub_cancel] at hs
 rw[hs,show 2*v+1-v=v+1 by omega] at h
 have hh:=congrArg (Nat.cast:ℕ→ℤ) h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh
 linear_combination 3*hh
theorem tower(m v n:ℕ)(hv:v≤m+1):
  6*(↑(∑d∈range n,∑s∈range (m-d+1),(v-d-s)):ℤ) =
  drop3 v-drop3 (↑(v-n:ℕ):ℤ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,sum_drop _ _ (by omega),Nat.sub_sub]
  ring
def axis(c d:ℕ):=c+d
theorem removed(hz:w≤z)(hp:w≤p)(hy:2*y≤w)
  (hq:q≤t)(ht:2*(t-q)≤w):
  6*(↑(∑x∈sourceCells w z p axis q t,cellLoss y x):ℤ) =
   drop3 (↑(y-(t-q):ℕ):ℤ)-drop3 (↑(y-2*(t-q)-1:ℕ):ℤ):=by
 let r:=t-q
 have hs:(∑x∈sourceCells w z p axis q t,cellLoss y x) =
   ∑d∈range (r+1),∑s∈range (w-2*r-d+1),(y-r-d-s):=by
  by_cases hm:r≤w-2*r
  · symm
    rw[sum_sigma']
    refine sum_bij' (fun x _=>(w-2*r-x.1-x.2,r-x.1,x.1,x.2))
     (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d,s⟩ hx
      simp only[mem_sigma,mem_range] at hx
      rw[sourceCells_mem]
      simp only[axis]
      unfold r at *
      omega
    · rintro ⟨b,c,d,s⟩ hx
      rw[sourceCells_mem] at hx
      unfold axis at hx
      simp only[mem_sigma,mem_range,r]
      omega
    · rintro ⟨d,s⟩ _
      rfl
    · rintro ⟨b,c,d,s⟩ hx
      rw[sourceCells_mem] at hx
      unfold axis at hx
      simp only[Prod.mk.injEq,true_and,and_true,r]
      omega
    · rintro ⟨d,s⟩ hx
      simp only[mem_sigma,mem_range] at hx
      dsimp only[cellLoss]
      omega
  let nn:=w-2*r+1
  have hx:(∑d∈range (r+1),∑s∈range (w-2*r-d+1),(y-r-d-s)) =
    ∑d∈range nn,∑s∈range (w-2*r-d+1),(y-r-d-s):=by
   symm
   apply sum_subset (range_mono (by unfold nn;omega))
   intro d hd hn
   simp only[mem_range,nn] at hd hn
   exact sum_eq_zero fun s _=>by omega
  rw[hx]
  symm
  rw[sum_sigma']
  refine sum_bij' (fun x _=>(w-2*r-x.1-x.2,r-x.1,x.1,x.2))
   (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,s⟩ hx
    simp only[mem_sigma,mem_range,nn] at hx
    rw[sourceCells_mem]
    simp only[axis]
    unfold r at *
    omega
  · rintro ⟨b,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold axis at hx
    simp only[mem_sigma,mem_range,nn,r]
    omega
  · rintro ⟨d,s⟩ _
    rfl
  · rintro ⟨b,c,d,s⟩ hx
    rw[sourceCells_mem] at hx
    unfold axis at hx
    simp only[Prod.mk.injEq,true_and,and_true,r]
    omega
  · rintro ⟨d,s⟩ hx
    simp only[mem_sigma,mem_range,nn] at hx
    dsimp only[cellLoss]
    omega
 rw[hs,tower _ _ _ (by unfold r;omega),show y-r-(r+1)=y-2*(t-q)-1 by unfold r;omega]
def clear(a w y q t:ℕ):ℤ:=
 let r:=t-q
 if q≤t∧2*r≤w then
  DoubleCut.integrated (w-2*r:ℕ) (a-r:ℕ) (min (w-2*r) r+1:ℕ) -
  drop3 (↑(y-r:ℕ):ℤ)+drop3 (↑(y-2*r-1:ℕ):ℤ) else 0
theorem clear_eq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  clear a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag q t).card:ℤ):=by
 have hmark (i j c d:ℕ):Finsupp.weight DoubleCut.tag (vec i j c d)=axis c d:=by
  rw[DoubleCut.tag_eq]
  rfl
 have hb:bareRow a w z p DoubleCut.tag q t=DoubleCut.rowC a w z p 2 (2*q) (2*t):=by
  ext x
  simp only[bareRow,DoubleCut.rowC,mem_filter,DoubleCut.mark_eq,ite_true,DoubleCut.tag_eq]
  constructor<;>rintro ⟨h,k⟩<;>exact⟨h,by omega⟩
 have hl: ∑x∈sourceCells w z p axis q t,cellLoss y x≤(bareRow a w z p DoubleCut.tag q t).card:=by
  rw[←removedRow_eq ha hy hmark]
  exact card_le_card (filter_subset ..)
 rw[row_slope_sub ha hy hmark,Nat.cast_sub hl,mul_sub]
 dsimp only[clear]
 split
 next hc=>
  have bare:6*((bareRow a w z p DoubleCut.tag q t).card:ℤ) =
    DoubleCut.integrated (w-2*(t-q):ℕ) (a-(t-q):ℕ) (min (w-2*(t-q)) (t-q)+1:ℕ):=by
   rw[hb,DoubleCut.volume_eq ha (Or.inl rfl)]
   change clearRow a w z p 2 (2*q) (2*t)=_
   rw[two_formula ha (by omega) (by omega) (by omega) (by omega)]
   unfold DoubleCut.choices
   rw[show 2*t-2*q=2*(t-q) by omega,show 2*(t-q)/2=t-q by omega,
    min_eq_right (by omega:t-q≤z)]
  rw[bare,removed hz hp hY hc.1 hc.2]
  ring
 next hc=>
  have he:bareRow a w z p DoubleCut.tag q t=∅ := by
   apply eq_empty_of_forall_notMem
   intro x hx
   simp only[bareRow,mem_filter,Hinge.inside,ord_eq,DoubleCut.tag_eq] at hx
   omega
  rw[he,card_empty] at hl ⊢
  rw[Nat.eq_zero_of_le_zero hl]
  simp
def bounds(w y q i j:ℕ):=
 decide (j≤q∨2*(i-q)>w∨(q≤ i∧2*j≤2*q+w+2 ∧
   (3*j≤3*q+w+3∨w+3*q≤3*i) ∧
   (j≤q+y∨q+y≤ i)∧(2*j≤2*q+y+1∨y+2*q≤2*i+1)))
theorem polyDrop{f:ℕ→ℕ}(hf:LinearOn n f):
  Cubic n (fun k=>drop3 (f k:ℤ)):=by
 have h:=hf.fits
 exact((h.mul (h.add (fixed 1))).mul (h.add (fixed 2))).cubic
theorem series(ha:w≤a)(hc:bounds w y q i j=true):Series (clear a w y q) 1 i j:=by
 intro r hr
 obtain rfl:r=0:=by omega
 let n:=many (j-i) 1 0
 have reach (k:ℕ) (hk:k<n):i+k<j:=by
  have:=(within (by decide:0<1) (by decide:0<1)).mp hk
  omega
 rw[bounds,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,h₃,h₄,h₅⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[clear,show ¬q≤ i+k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[clear,show ¬2*(i+k-q)≤w by omega]
 let f:=fun k=>i+k-q
 have hA:LinearOn n (fun k=>w-2*f k):=by
  refine⟨↑(w-2*(i-q)),-2,fun k hk=> ?_⟩
  have:=reach k hk
  dsimp only[f]
  omega
 have hB:LinearOn n (fun k=>a-f k):=by
  refine⟨↑(a-(i-q)),-1,fun k hk=> ?_⟩
  have:=reach k hk
  dsimp only[f]
  omega
 have hC:LinearOn n (fun k=>min (w-2*f k) (f k)+1):=by
  rcases h₃ with h₃|h₃
  · refine⟨↑(i-q+1),1,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  · refine⟨↑(w-2*(i-q)+1),-2,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
 have hD:LinearOn n (fun k=>y-f k):=by
  rcases h₄ with h₄|h₄
  · refine⟨↑(y-(i-q)),-1,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have hE:LinearOn n (fun k=>y-2*f k-1):=by
  rcases h₅ with h₅|h₅
  · refine⟨↑(y-2*(i-q)-1),-2,fun k hk=> ?_⟩
    have:=reach k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine((hA.integrate hB hC).sub ((polyDrop hD).sub (polyDrop hE))).congr fun k hk=> ?_
 have:=reach k hk
 simp only[clear,f,Nat.add_zero,one_mul,if_pos (by omega:q≤ i+k∧2*(i+k-q)≤w)]
 ring
def addBreak(x:ℕ):List ℕ→ List ℕ
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::addBreak x ys
def sorted:List ℕ→ List ℕ
 | []=>[]
 | x::xs=>addBreak x (sorted xs)
def edges(w y q:ℕ):=[q,q+w/3+1,q+w/2+1,q+y,q+(y+1)/2]
def plan(a w b y g:ℕ):RowPlan where
 eval:=fun t=>clear a w y 0 t-clear (a-b) (w-6) (y+g-6) 2 t
 stride:=1
 valid:=fun i j=>bounds w y 0 i j && bounds (w-6) (y+g-6) 2 i j
 breaks:=sorted (edges w y 0 ++ edges (w-6) (y+g-6) 2)
theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hz':w-6≤z')(hp':w-6≤p')
  (h:∀t,(row ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag 0 t).card):
  (plan a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2):=by
 refine⟨Nat.succ_pos 0,?_,?_⟩
 · intro t
   simp only[plan,increment,Nat.cast_sub (h t),clear_eq ha hy hY hz hp,
    clear_eq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series ha' hj.2)
end Aster71.SlopeTrim.PairOrder
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a b w z p q r i j t l y g s L₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}
theorem widen_tag:
  roof φ l ⟨a,w,w,w,L₀⟩ DoubleCut.tag (t+1)≤DoubleCut.roofC φ l a w w w 2 (2*t+1):=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine DoubleCut.tail_memC.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 apply DoubleCut.strip_memC.mpr
 refine⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,(DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
 rw[DoubleCut.tag_eq] at ht
 rw[DoubleCut.mark_eq,if_pos rfl]
 omega
theorem tag_ord(x:Shape):Finsupp.weight DoubleCut.tag x≤ord x:=by
 rw[DoubleCut.tag_eq,ord_eq]
 omega
namespace Bare
open Swell.PairCalc
def zone(a w z p:ℕ):=w≤a∧w≤2*min p (w/2)+min z (w/3)
instance:Decidable (zone a w z p):=by unfold zone;infer_instance
theorem raw(ha:w≤a)(hL:a+w≤L₀)(z p q t:ℕ):
  whole a w (min z (w/3)) (min p (w/2)) q t =
   12*((row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t).card:ℤ):=by
 have he:row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t =
   bareRow a w (min z (w/3)) (min p (w/2)) Banner.scaleLin q t:=by
  ext x
  simp only[row,FrameBounds.cells,Bevel.tiles,bareRow,mem_filter,Hinge.inside,Bevel.slope_eq,ord_eq]
  constructor
  · rintro ⟨⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩
    exact⟨⟨h₁,h₂,by omega,by omega⟩,h₆⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₆⟩
    exact⟨⟨⟨h₁,h₂,by omega,by omega⟩,by omega⟩,h₆⟩
 rw[he,paired_bare ha]
 rfl
def plan(a w z p b r:ℕ):RowPlan:=
 let Z₁:=min z (w/3)
 let P₁:=min p (w/2)
 let Z₂:=min (z-1) ((w-6)/3)
 let P₂:=min (p-r) ((w-6)/2)
 { eval:=fun t=>whole a w Z₁ P₁ 0 t-whole (a-b) (w-6) Z₂ P₂ 3 t
   stride:=2
   valid:=fun i j=>gate w Z₁ P₁ 0 i j && gate (w-6) Z₂ P₂ 3 i j
   breaks:=sorted (edges w Z₁ P₁ 0 ++ edges (w-6) Z₂ P₂ 3) }
theorem sound(ha:zone a w z p)(hb:zone (a-b) (w-6) (z-1) (p-r))
  (hs:a-b+(w-6)≤L₀)
  (h:∀t,(row ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t).card ≤
   (row ⟨a,w,z,p,a+w⟩ Banner.scaleLin 0 t).card):
  (plan a w z p b r).Sound
   (fun t=>2*increment ⟨a,w,z,p,a+w⟩ ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t):=by
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   dsimp only[plan]
   rw[raw ha.1 le_rfl,raw hb.1 hs,increment,Nat.cast_mul,Nat.cast_sub (h t)]
   norm_num
   ring
 intro i j hj
 dsimp only[plan] at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha.1 (by omega) (by omega) ha.2 hj.1).sub (phase hb.1 (by omega) (by omega) hb.2 hj.2)
theorem direct(ha:zone a w z p)(hb:zone (a-b) (w-6) (z-1) (p-r))
  (hw:6≤w)(hd:b≤a)(hg:g≤6)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,p,a+w⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=6)(hZ:Clipped.endWeight H=1)
  (hP:Bevel.topPair H=r)(hS:Bevel.topSlope H=b+g)(hT:Banner.widthLin H=3):
  (plan a w z p b r).Sound (fun t=>2*increment ⟨a,w,z,p,a+w⟩
   (FrameBounds.residual ⟨a,w,z,p,a+w⟩ H) Banner.scaleLin (Banner.widthLin H) t):=by
 have hm:=row_order (ω:=Banner.scaleLin) hp hh hf
 change ∀t,(row _ _ (Banner.widthLin H) t).card≤_ at hm
 simp only[FrameBounds.residual,hdg,hind,hZ,hP,hS,hT] at hm ⊢
 exact sound ha hb (by omega) hm
end Bare
namespace PairOrder
theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hw:6≤w)(hd:b≤a)(hg:6≤y+g)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=6)(hZ:Clipped.endWeight H=1)
  (hP:Bevel.topPair H=2)(hS:Bevel.topSlope H=b+g):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) DoubleCut.tag (Bevel.topPair H)):=by
 have hm:=row_order (ω:=DoubleCut.tag) hp hh hf
 change ∀t,(row _ _ (Bevel.topPair H) t).card≤_ at hm
 have hs:a+w-y-(b+g)=a-b+(w-6)-(y+g-6):=by omega
 simp only[FrameBounds.residual,hdg,hind,hZ,hP,hS,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY' (by omega) (by omega) hm
end PairOrder
end Aster71.SlopeTrim
end
end
