import ProximityPrize.SubmissionLower.Plain107
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim.OrdinaryOrder
section
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a w z b u t q y g i j n p v L₀:ℕ}
set_option maxHeartbeats 3200000
/-- The first exponent excluded by the third-coordinate cap is z+1.
    Removing this power reduces the index by 3*(z+1). -/
def excess(a w z q n:ℕ):ℤ:=
 if 3*(z+1)≤w then plainEval (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) n else 0

theorem excess_eq(ha:w≤a)(z q n:ℕ):
  excess a w z q n =
   6*(((Banner.row a w q n).filter fun x=> ¬ x 3≤z).card:ℤ):=by
 rw[excess]
 split
 · rename_i h
   rw[plainEval_eq (by omega:w-3*(z+1)≤a-(z+1))]
   let d:Shape:=Finsupp.single 3 (z+1)
   have shift (x:Shape):
     x∈Banner.row (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) n↔
     x+d∈(Banner.row a w q n).filter fun x=> ¬ x 3≤z:=by
    simp only[Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq,
     d,Finsupp.add_apply,Finsupp.single_apply]
    norm_num
    omega
   congr 2
   refine card_bij (fun x _=>x+d) (fun x hx=>(shift x).mp hx)
    (fun _ _ _ _ he=>add_right_cancel he) ?_
   intro x hx
   have hl:¬ x 3≤z:=(mem_filter.mp hx).2
   have hd:d≤x:=by
    intro k
    simp only[d,Finsupp.single_apply]
    split
    · subst k;omega
    exact Nat.zero_le _
   exact⟨x-d,(shift _).mpr (by rwa[tsub_add_cancel_of_le hd]),tsub_add_cancel_of_le hd⟩
 · have he:((Banner.row a w q n).filter fun x=> ¬ x 3≤z)= ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    rw[mem_filter,Banner.row,mem_filter,entry,ord_eq] at hx
    omega
   rw[he]
   simp

def rate(a w z y q n:ℕ):ℤ:=FiveOrder.value a w y q n-excess a w z q n

/-- The slope cap removes only exponents with x₂+2*x₃ < y.
    Thus every term above the third-coordinate cap survives that cut. -/
theorem rate_eq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:y≤2*z)
  (hp:w≤p)(hv:min v w=min z w)(hL:min L₀ (a+w)=a+w-y)(q n:ℕ):
  rate a w z y q n =
   6*((row ⟨a,w,v,p,L₀⟩ Banner.scale q n).card:ℤ):=by
 let full:=row ⟨a,w,w,w,a+w-y⟩ Banner.scale q n
 have h₁:full.filter (fun x=>x 3≤z)=row ⟨a,w,v,p,L₀⟩ Banner.scale q n:=by
  ext x
  simp only[full,row,FrameBounds.cells,mem_filter,Bevel.tile,ord_eq]
  omega
 have h₂:full.filter (fun x=> ¬ x 3≤z) =
   (Banner.row a w q n).filter fun x=> ¬ x 3≤z:=by
  ext x
  simp only[full,row,FrameBounds.cells,mem_filter,Bevel.tile,Banner.row,Banner.tail,
   entry,ord_eq]
  omega
 have hc:=card_filter_add_card_filter_not (s:=full) (fun x=>x 3≤z)
 rw[h₁,h₂] at hc
 rw[rate,FiveOrder.value_eq ha hy hY (le_refl w) (le_refl w),excess_eq ha]
 unfold full at hc
 omega

def valid(w z y q i j:ℕ):Bool:=
 FiveOrder.valid w y q i j &&
  (if 3*(z+1)≤w then ordinarySlice (w-3*(z+1)) (q+3*(z+1)) i j else true)

theorem series(ha:w≤a)(hc:valid w z y q i j=true):
  Series (rate a w z y q) 6 i j:=by
 rw[valid,Bool.and_eq_true] at hc
 refine(FiveOrder.series ha hc.1).sub ?_
 by_cases h:3*(z+1)≤w
 · have h':=hc.2
   rw[if_pos h] at h'
   have eq:excess a w z q=plainEval (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)):=
    funext fun _=>if_pos h
   rw[eq]
   exact ordinary_eval_series (by omega) h'
 intro r hr
 exact Cubic.zero fun k _=>if_neg h

def edges(w z y q:ℕ):=
 if 3*(z+1)≤w then (q+3*(z+1)) :: FiveOrder.edges w y q else FiveOrder.edges w y q

def plan(a w z b u t q y g:ℕ):RowPlan where
 eval:=fun n=>rate a w z y 0 n-rate (a-b) (w-u) (z-t) (y+g-u) q n
 stride:=6
 valid:=fun i j=>valid w z y 0 i j && valid (w-u) (z-t) (y+g-u) q i j
 breaks:=PairOrder.sorted (edges w z y 0 ++ edges (w-u) (z-t) (y+g-u) q)

theorem sound(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:y≤2*z)
  (ha':w-u≤a-b)(hy':y+g-u≤a-b-(w-u))(hY':2*(y+g-u)≤w-u)(hz':y+g-u≤2*(z-t))
  (hp:w-u≤p)(hv:min v (w-u)=min (z-t) (w-u))
  (hL:min L₀ (a-b+(w-u))=a-b+(w-u)-(y+g-u))
  (h:∀n,(row ⟨a-b,w-u,v,p,L₀⟩ Banner.scale q n).card ≤
   (row ⟨a,w,z,w,a+w-y⟩ Banner.scale 0 n).card):
  (plan a w z b u t q y g).Sound
   (increment ⟨a,w,z,w,a+w-y⟩ ⟨a-b,w-u,v,p,L₀⟩ Banner.scale q):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro n
   change rate a w z y 0 n-rate (a-b) (w-u) (z-t) (y+g-u) q n=_
   rw[increment,Nat.cast_sub (h n),mul_sub,
    rate_eq (v:=z) (L₀:=a+w-y) ha hy hY hz (le_refl w) rfl (min_eq_left (Nat.sub_le _ _)),
    rate_eq ha' hy' hY' hz' hp hv hL]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(series ha hj.1).sub (series ha' hj.2)

variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}

theorem direct_aux(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:y≤2*z)
  (ha':w-u≤a-b)(hy':y+g-u≤a-b-(w-u))(hY':2*(y+g-u)≤w-u)(hz':y+g-u≤2*(z-t))
  (hw:u≤w)(hd:b≤a)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)
  (hZ:min (z-Clipped.endWeight H) (w-u)=min (z-t) (w-u))
  (hP:Bevel.topPair H≤u)(hS:Bevel.topSlope H=b+g)(hT:Banner.width H=q):
  (plan a w z b u t q y g).Sound (increment ⟨a,w,z,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,z,w,a+w-y⟩ H) Banner.scale q):=by
 have hm:=row_order (ω:=Banner.scale) hp hh hf
 change ∀n,(row _ _ (Banner.width H) n).card≤_ at hm
 simp only[FrameBounds.residual,hdg,hind,hS,hT] at hm ⊢
 exact sound ha hy hY hz ha' hy' hY' hz' (Nat.sub_le_sub_left hP w) hZ (by omega) hm

theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:y≤2*z)
  (ha':w-u≤a-b)(hy':y+g-u≤a-b-(w-u))(hY':2*(y+g-u)≤w-u)(hz':y+g-u≤2*(z-t))
  (hw:u≤w)(hd:b≤a)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)(hZ:Clipped.endWeight H=t)
  (hP:Bevel.topPair H≤u)(hS:Bevel.topSlope H=b+g)(hT:Banner.width H=q):
  (plan a w z b u t q y g).Sound (increment ⟨a,w,z,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,z,w,a+w-y⟩ H) Banner.scale q):=
 direct_aux ha hy hY hz ha' hy' hY' hz' hw hd hp hh hf hdg hind (by rw[hZ]) hP hS hT

theorem plain(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-u≤a-b)(hy':y+g-u≤a-b-(w-u))(hY':2*(y+g-u)≤w-u)
  (hw:u≤w)(hd:b≤a)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)(hZ:Clipped.endWeight H≤u)
  (hP:Bevel.topPair H≤u)(hS:Bevel.topSlope H=b+g)(hT:Banner.width H=q):
  (plan a w w b u u q y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) Banner.scale q):=
 direct_aux ha hy hY (by omega) ha' hy' hY' (by omega) hw hd hp hh hf hdg hind
  (by omega) hP hS hT
end
section
open Finset Swell Step14
variable{s t w z u i j x y q n c:ℕ}
variable{p:RowPlan}{f:ℕ→ℕ}{xs:List Node}
set_option maxHeartbeats 3200000
/-- At width eight and end weight two, the simultaneous capacity bound
    also limits the index by n+z. -/
def ramp(z u t q n:ℕ):ℕ:=
 if u=8∧t=2 then min (q*n/6) (n+z) else q*n/(6*radius u)

def offsetChord(p:RowPlan)(z s t i x j y:ℕ):=
 let a:=min t (max s (i-z))
 let d:=j-i
 let b:=y-x
 RowPlan.add (p.constantSum s a x)
  (p.splitSum t ((x:ℤ)*d+((z:ℤ)-i)*b) b d a p.breaks)

theorem offsetChord_sound(h:p.Sound f)(hs:s≤t)(hi:i<j)
  (hh:offsetChord p z s t i x j y=some c):
  (∑k∈Ico s t,f k*(x+(k+z-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s (i-z))
 obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add (le_trans (le_of_eq ?_) (RowPlan.constant_sound h hm))
  (RowPlan.split_sound h (by omega:0<j-i) hn ?_)
 · refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   try dsimp only[a] at hk
   simp[show k+z-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤k+z:=by dsimp only[a] at hk;omega
 have hb:(↑((k+z-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(k+z-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((k+z-i)*(y-x)) (j-i)
 rw[Nat.cast_sub hi',Nat.cast_add] at hb
 rw[Nat.cast_add]
 linear_combination hb

def offsetSum(p:RowPlan)(z w s i x:ℕ):List Node→Option ℕ
 | []=>p.constantSum s (w+1) x
 | ⟨j,y⟩ :: xs=>
  let r:=max s (min (w+1) (j+1-z))
  if i<j then RowPlan.add (offsetChord p z s r i x j y) (offsetSum p z w r j y xs)
  else none

theorem offsetSum_sound(h:p.Sound f)(hs:s≤w+1)
  (hh:offsetSum p z w s i x xs=some c):
  (∑k∈Ico s (w+1),f k*march (k+z) i x xs)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[march]
  exact RowPlan.constant_sound h hh
 | cons a xs ih=>
  rcases a with ⟨j,y⟩
  rw[offsetSum] at hh
  split at hh
  · rename_i hi
    let r:=max s (min (w+1) (j+1-z))
    obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (offsetChord_sound h ha hi hm))
     (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      try dsimp only[r] at hk
      rw[march,ite_eq_left (by omega:k+z≤j)]
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    try dsimp only[r] at hk
    rw[march,ite_eq_right (by omega:¬k+z≤j)]
  contradiction

def pivot(w z q:ℕ):=if q≤6 then w else min w (6*z/(q-6))

theorem before(hk:n≤pivot w z q):q*n/6≤n+z:=by
 have hx:(q-6)*n≤6*z:=by
  unfold pivot at hk
  split at hk
  · rw[Nat.sub_eq_zero_of_le (by omega:q≤6),zero_mul]
    omega
  · rw[Nat.mul_comm]
    exact(Nat.le_div_iff_mul_le (by omega:0<q-6)).mp (le_min_iff.mp hk).2
 rw[Nat.sub_mul] at hx
 omega

theorem beyond(hk:pivot w z q<n)(hw:n≤w):n+z≤q*n/6:=by
 have hx:6*z<(q-6)*n:=by
  unfold pivot at hk
  split at hk
  · omega
  · rw[Nat.mul_comm (q-6) n]
    exact(Nat.div_lt_iff_lt_mul (by omega:0<q-6)).mp (by omega:6*z/(q-6)<n)
 rw[Nat.sub_mul] at hx
 omega

def tally(x:Nodes)(p:RowPlan)(w z u t q:ℕ):=
 if u=8∧t=2 then
  let k:=pivot w z q
  RowPlan.add (p.scaled k 8 q 0 0 x.origin x.rest)
   (offsetSum p z w (k+1) 0 x.origin x.rest)
 else p.scaled w u q 0 0 x.origin x.rest

def test(x:Nodes)(p:RowPlan)(w z u t q c:ℕ):Bool:=
 match tally x p w z u t q with
 | some v=>decide (v≤c)
 | none=>false

theorem bound{x:Nodes}(hs:p.Sound f)(hq:0<q)
  (hc:test x p w z u t q c=true):
  ∑n∈range (w+1),f n*march (ramp z u t q n) 0 x.origin x.rest≤c:=by
 unfold test at hc
 split at hc
 · rename_i v hv
   rw[decide_eq_true_eq] at hc
   refine le_trans ?_ hc
   rw[range_eq_Ico]
   rw[tally] at hv
   split at hv
   · rename_i h
     obtain⟨l,r,hl,hr,rfl⟩:=RowPlan.add_some hv
     have hp:pivot w z q+1≤w+1:=by unfold pivot;split<;>omega
     rw[←sum_Ico_consecutive _ (Nat.zero_le _) hp]
     refine add_le_add
      (le_trans (le_of_eq ?_) (RowPlan.scaled_sound hs (Nat.zero_le _) hq hl))
      (le_trans (le_of_eq ?_) (offsetSum_sound hs hp hr))
     · refine sum_congr rfl fun n hn=> ?_
       have hk:=before (Nat.le_of_lt_succ (mem_Ico.mp hn).2)
       rw[ramp,if_pos h,min_eq_left hk]
       rfl
     refine sum_congr rfl fun n hn=> ?_
     rw[mem_Ico] at hn
     rw[ramp,if_pos h,min_eq_right (beyond (by omega:pivot w z q<n) (by omega))]
   · rename_i h
     simp only[ramp,if_neg h]
     exact RowPlan.scaled_sound hs (Nat.zero_le _) hq hv
 contradiction

end
end Aster71.SlopeTrim.OrdinaryOrder
end
set_option maxHeartbeats 3600000
open Finset
namespace Aster71.SlopeTrim.Fast
section
/-- Common scaling factor for the zeroth and first moments. -/
def factor:ℤ:=25920

def ways(n:ℕ):=(n+6-3*(n%2))/6

def baseCoeffs(n:ℕ):ℕ×ℕ×ℕ×ℕ×ℕ×ℕ:=
 if n<6 then
  if n%6=0 then (0,
    0,
    0,
    0,
    0,
    0) else
  if n%6=1 then (25920,
    25920,
    0,
    0,
    0,
    0) else
  if n%6=2 then (25920,
    25920,
    0,
    0,
    0,
    0) else
  if n%6=3 then (51840,
    51840,
    51840,
    51840,
    103680,
    103680) else
  if n%6=4 then (77760,
    103680,
    129600,
    207360,
    336960,
    570240) else
  (103680,
    129600,
    233280,
    311040,
    751680,
    984960)
 else
  let m:=n/6-1
  if n%6=0 then (m*(77760*m+207360)+129600,
    m*(m*(51840*m+246240)+375840)+181440,
    m*(m*(311040*m+1049760)+1101600)+362880,
    m*(m*(m*(233280*m+1270080)+2462400)+1995840)+570240,
    m*(m*(m*(1399680*m+5909760)+8955360)+5844960)+1399680,
    m*(m*(m*(m*(1119744*m+6998400)+16752960)+19206720)+10613376)+2280960) else
  if n%6=1 then (m*(77760*m+233280)+181440,
    m*(m*(51840*m+272160)+479520)+285120,
    m*(m*(311040*m+1205280)+1568160)+673920,
    m*(m*(m*(233280*m+1425600)+3240000)+3240000)+1192320,
    m*(m*(m*(1399680*m+6842880)+12687840)+10510560)+3265920,
    m*(m*(m*(m*(1119744*m+7931520)+22351680)+31337280)+21810816)+6013440) else
  if n%6=2 then (m*(77760*m+259200)+207360,
    m*(m*(51840*m+298080)+557280)+336960,
    m*(m*(311040*m+1360800)+1905120)+855360,
    m*(m*(m*(233280*m+1581120)+3888000)+4095360)+1555200,
    m*(m*(m*(1399680*m+7776000)+15798240)+13957920)+4536000,
    m*(m*(m*(m*(1119744*m+8864640)+27328320)+41005440)+29975616)+8553600) else
  if n%6=3 then (m*(77760*m+285120)+259200,
    m*(m*(51840*m+324000)+660960)+440640,
    m*(m*(311040*m+1516320)+2423520)+1270080,
    m*(m*(m*(233280*m+1736640)+4717440)+5546880)+2384640,
    m*(m*(m*(1399680*m+8709120)+20152800)+20593440)+7853760,
    m*(m*(m*(m*(1119744*m+9797760)+33549120)+56350080)+46564416)+15189120) else
  if n%6=4 then (m*(77760*m+311040)+311040,
    m*(m*(51840*m+349920)+790560)+596160,
    m*(m*(311040*m+1671840)+2967840)+1736640,
    m*(m*(m*(233280*m+1892160)+5728320)+7646400)+3784320,
    m*(m*(m*(1399680*m+9642240)+24818400)+28291680)+12052800,
    m*(m*(m*(m*(1119744*m+10730880)+41014080)+78045120)+73858176)+27786240) else
  (m*(77760*m+336960)+362880,
    m*(m*(51840*m+375840)+894240)+699840,
    m*(m*(311040*m+1827360)+3538080)+2255040,
    m*(m*(m*(233280*m+2047680)+6609600)+9305280)+4821120,
    m*(m*(m*(1399680*m+10575360)+29795040)+37104480)+17236800,
    m*(m*(m*(m*(1119744*m+11664000)+47856960)+96811200)+96667776)+38154240)

def flat(χ₀ ω₀:ℤ)(n:ℕ):ℤ×ℤ:=
 let z:=baseCoeffs n
 let l:=χ₀*z.1+z.2.1
 let h:=χ₀*z.2.2.1+z.2.2.2.1
 let j:=χ₀*z.2.2.2.2.1+z.2.2.2.2.2
 (3*(ω₀*l-h),3*(ω₀*h-j))

theorem flat_step(χ₀ ω₀:ℤ)(n:ℕ):
  let d:=factor*(3*(ω₀-n)*ways n*(χ₀+(n%2:ℕ)+ways n))
  (flat χ₀ ω₀ (n+1)).1-(flat χ₀ ω₀ n).1=d ∧
   (flat χ₀ ω₀ (n+1)).2-(flat χ₀ ω₀ n).2=n*d:=by
 by_cases h:n<6
 · interval_cases n<;>norm_num[flat,baseCoeffs,factor,ways]<;>(try constructor)<;>ring
 have he:¬n+1<6:=by omega
 let k:=n/6-1
 have hR:n%6=0∨n%6=1∨n%6=2∨n%6=3∨n%6=4∨n%6=5:=by omega
 rcases hR with r | r | r | r | r | r
 · have hk:n=6*k+6:=by dsimp[k];omega
   have hw:ways n=k+2:=by unfold ways;omega
   have hp:n%2=0:=by omega
   have ht:(n+1)%6=1:=by omega
   have hs:(n+1)/6-1=k+0:=by omega
   simp only[flat,baseCoeffs,factor,if_neg he,if_neg h,hw,hp,r,ht,hs,show n/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+7:=by dsimp[k];omega
   have hw:ways n=k+1:=by unfold ways;omega
   have hp:n%2=1:=by omega
   have ht:(n+1)%6=2:=by omega
   have hs:(n+1)/6-1=k+0:=by omega
   simp only[flat,baseCoeffs,factor,if_neg he,if_neg h,hw,hp,r,ht,hs,show n/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+8:=by dsimp[k];omega
   have hw:ways n=k+2:=by unfold ways;omega
   have hp:n%2=0:=by omega
   have ht:(n+1)%6=3:=by omega
   have hs:(n+1)/6-1=k+0:=by omega
   simp only[flat,baseCoeffs,factor,if_neg he,if_neg h,hw,hp,r,ht,hs,show n/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+9:=by dsimp[k];omega
   have hw:ways n=k+2:=by unfold ways;omega
   have hp:n%2=1:=by omega
   have ht:(n+1)%6=4:=by omega
   have hs:(n+1)/6-1=k+0:=by omega
   simp only[flat,baseCoeffs,factor,if_neg he,if_neg h,hw,hp,r,ht,hs,show n/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+10:=by dsimp[k];omega
   have hw:ways n=k+2:=by unfold ways;omega
   have hp:n%2=0:=by omega
   have ht:(n+1)%6=5:=by omega
   have hs:(n+1)/6-1=k+0:=by omega
   simp only[flat,baseCoeffs,factor,if_neg he,if_neg h,hw,hp,r,ht,hs,show n/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+11:=by dsimp[k];omega
   have hw:ways n=k+2:=by unfold ways;omega
   have hp:n%2=1:=by omega
   have ht:(n+1)%6=0:=by omega
   have hs:(n+1)/6-1=k+1:=by omega
   simp only[flat,baseCoeffs,factor,if_neg he,if_neg h,hw,hp,r,ht,hs,show n/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
end
section
def tetra(n:ℕ):=(n:ℤ)*(n+1:ℤ)*(n+2:ℤ)

def taN(n:ℕ):ℕ×ℕ:=
 if n<2 then
  if n%2=0 then (0,
    0) else
  (0,
    0)
 else
  let m:=n/2-1
  if n%2=0 then (m*(m*(m*(12960*m+103680)+298080)+362880)+155520,
    m*(m*(m*(m*(20736*m+187920)+660960)+1134000)+951264)+311040) else
  (m*(m*(m*(12960*m+129600)+453600)+648000)+311040,
    m*(m*(m*(m*(20736*m+239760)+1049760)+2170800)+2117664)+777600)

def ta(n:ℕ):ℤ×ℤ:=
 let p:=taN n
 (p.1,p.2)

theorem ta_step(n:ℕ):
  let d:=25920*tetra (n/2)
  (ta n).1-(ta (n-1)).1=d∧(ta n).2-(ta (n-1)).2=n*d:=by
 by_cases h:n<3
 · interval_cases n<;>decide
 have h₀:¬n<2:=by omega
 have h₁:¬n-1<2:=by omega
 let k:=(n-1)/2-1
 have e:n%2=0∨n%2=1:=by omega
 rcases e with e | e
 · have hk:n=2*k+4:=by dsimp[k];omega
   have hw:n/2=1*k+2:=by omega
   have ht:(n-1)%2=1:=by omega
   have hj:n/2-1=k+1:=by omega
   simp only[ta,taN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-1)/2-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=2*k+3:=by dsimp[k];omega
   have hw:n/2=1*k+1:=by omega
   have ht:(n-1)%2=0:=by omega
   have hj:n/2-1=k+0:=by omega
   simp only[ta,taN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-1)/2-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
def tbN(n:ℕ):ℕ×ℕ:=
 if n<6 then
  if n%6=0 then (0,
    0) else
  if n%6=1 then (0,
    0) else
  if n%6=2 then (0,
    0) else
  if n%6=3 then (77760,
    233280) else
  if n%6=4 then (77760,
    311040) else
  (155520,
    622080)
 else
  let m:=n/6-1
  if n%6=0 then (m*(m*(m*(77760*m+466560)+1049760)+1049760)+388800,
    m*(m*(m*(m*(373248*m+2643840)+7516800)+10730880)+7661952)+2177280) else
  if n%6=1 then (m*(m*(m*(77760*m+518400)+1244160)+1270080)+466560,
    m*(m*(m*(m*(373248*m+2954880)+9072000)+13530240)+9839232)+2799360) else
  if n%6=2 then (m*(m*(m*(77760*m+570240)+1516320)+1723680)+699840,
    m*(m*(m*(m*(373248*m+3265920)+11145600)+18506880)+14919552)+4665600) else
  if n%6=3 then (m*(m*(m*(77760*m+622080)+1866240)+2488320)+1244160,
    m*(m*(m*(m*(373248*m+3576960)+13737600)+26438400)+25468992)+9797760) else
  if n%6=4 then (m*(m*(m*(77760*m+673920)+2138400)+2941920)+1477440,
    m*(m*(m*(m*(373248*m+3888000)+15914880)+32037120)+31767552)+12441600) else
  (m*(m*(m*(77760*m+725760)+2488320)+3706560)+2021760,
    m*(m*(m*(m*(373248*m+4199040)+18610560)+40590720)+43535232)+18351360)

def tb(n:ℕ):ℤ×ℤ:=
 let p:=tbN n
 (p.1,p.2)

theorem tb_step(n:ℕ):
  let d:=12960*tetra (n/3)
  (tb n).1-(tb (n-2)).1=d∧(tb n).2-(tb (n-2)).2=n*d:=by
 by_cases h:n<8
 · interval_cases n<;>decide
 have h₀:¬n<6:=by omega
 have h₁:¬n-2<6:=by omega
 let k:=(n-2)/6-1
 have e:n%6=0∨n%6=1∨n%6=2∨n%6=3∨n%6=4∨n%6=5:=by omega
 rcases e with e | e | e | e | e | e
 · have hk:n=6*k+12:=by dsimp[k];omega
   have hw:n/3=2*k+4:=by omega
   have ht:(n-2)%6=4:=by omega
   have hj:n/6-1=k+1:=by omega
   simp only[tb,tbN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-2)/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+13:=by dsimp[k];omega
   have hw:n/3=2*k+4:=by omega
   have ht:(n-2)%6=5:=by omega
   have hj:n/6-1=k+1:=by omega
   simp only[tb,tbN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-2)/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+8:=by dsimp[k];omega
   have hw:n/3=2*k+2:=by omega
   have ht:(n-2)%6=0:=by omega
   have hj:n/6-1=k+0:=by omega
   simp only[tb,tbN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-2)/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+9:=by dsimp[k];omega
   have hw:n/3=2*k+3:=by omega
   have ht:(n-2)%6=1:=by omega
   have hj:n/6-1=k+0:=by omega
   simp only[tb,tbN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-2)/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+10:=by dsimp[k];omega
   have hw:n/3=2*k+3:=by omega
   have ht:(n-2)%6=2:=by omega
   have hj:n/6-1=k+0:=by omega
   simp only[tb,tbN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-2)/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=6*k+11:=by dsimp[k];omega
   have hw:n/3=2*k+3:=by omega
   have ht:(n-2)%6=3:=by omega
   have hj:n/6-1=k+0:=by omega
   simp only[tb,tbN,tetra,hw,e,ht,if_neg h₀,if_neg h₁,hj,show(n-2)/6-1=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
end
end Aster71.SlopeTrim.Fast
noncomputable section
namespace Aster71.SlopeTrim.Fast
open Finset Swell
variable{a w z b u t y g n q s f:ℕ}
abbrev Prefix:=ℕ→ℤ×ℤ

def Exact(P:Prefix)(h:ℕ→ℤ):Prop:=
 ∀n,(P (n+1)).1-(P n).1=factor*h n ∧
  (P (n+1)).2-(P n).2=(n:ℤ)*(factor*h n)

def remove(y n:ℕ):ℤ×ℤ:=
 if y=0 then (0,0) else
  let A:=2*y
  let B:=3*y-1
  let l:=ta (A-n)
  let r:=tb (B-2*n)
  (l.1-2*r.1,A*l.1-l.2-(B*r.1-r.2))

theorem remove_eq(y n:ℕ):
  let d:=factor*(tetra (y-1-2*n/3)-tetra (y-(n+1)/2))
  (remove y (n+1)).1-(remove y n).1=d ∧
   (remove y (n+1)).2-(remove y n).2=n*d:=by
 by_cases h:y=0
 · subst y;simp[remove,tetra]
 have sub (a i:ℕ) (d:ℕ) (hd:0<d):
   (↑(a-i:ℕ):ℤ)*tetra ((a-i)/d)=((a:ℤ)-i)*tetra ((a-i)/d):=by
  by_cases hi:i≤a
  · rw[Nat.cast_sub hi]
  rw[Nat.sub_eq_zero_of_le (by omega:a≤ i)]
  simp[tetra]
 obtain⟨h₁,h₂⟩:=ta_step (2*y-n)
 obtain⟨h₃,h₄⟩:=tb_step (3*y-1-2*n)
 rw[←mul_assoc,mul_right_comm,sub _ _ _ (by decide)] at h₂
 rw[←mul_assoc,mul_right_comm,sub _ _ _ (by decide)] at h₄
 have hA:(2*y-n)/2=y-(n+1)/2:=by omega
 have hB:(3*y-1-2*n)/3=y-1-2*n/3:=by omega
 rw[hA] at h₁ h₂
 rw[hB] at h₃ h₄
 simp only[remove,if_neg h,show 2*y-(n+1)=2*y-n-1 by omega,
  show 3*y-1-2*(n+1)=3*y-1-2*n-2 by omega,factor]
 constructor
 · linear_combination -h₁+2*h₃
 · push_cast at h₂ h₄ ⊢
   linear_combination -(2*(y:ℤ))*h₁+h₂+(↑(3*y-1:ℕ):ℤ)*h₃-h₄

def core(a w y:ℕ):Prefix:=fun n=>
 let j:=min n (w+1)
 let d:=flat (2*(a:ℤ)+1-w) (w+1) j
 let c:=remove y j
 (d.1+c.1,d.2+c.2)

theorem core_exact(ha:w≤a)(y:ℕ):
  Exact (core a w y) (FiveOrder.value a w y 0):=by
 intro n
 by_cases h:n≤w
 · have hv:FiveOrder.value a w y 0 n =
     3*((w:ℤ)+1-n)*ways n*(2*(a:ℤ)+1-w+(n%2:ℕ)+ways n) +
      (tetra (y-1-2*n/3)-tetra (y-(n+1)/2)):=by
    simp only[FiveOrder.value,FiveOrder.lost,plainEval,Nat.zero_le,if_true,Nat.sub_zero,
     true_and,if_pos h]
    rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    unfold tetra PairOrder.drop3
    push_cast
    unfold ways num
    ring
   have hd:=flat_step (2*(a:ℤ)+1-w) (w+1) n
   have hc:=remove_eq y n
   simp only[core,min_eq_left (by omega:n≤w+1),min_eq_left (by omega:n+1≤w+1),hv]
   constructor
   · linear_combination hd.1+hc.1
   · linear_combination hd.2+hc.2
 have hv:FiveOrder.value a w y 0 n=0:=by
  simp[FiveOrder.value,FiveOrder.lost,plainEval,h,Nat.sub_eq_zero_of_le (by omega:w+1≤n)]
 simp only[core,min_eq_right (by omega:w+1≤n),min_eq_right (by omega:w+1≤n+1),hv]
 simp


def postpone(P:Prefix)(q:ℕ):Prefix:=fun n=>
 let s:=P (n-q)
 (s.1,s.2+(q:ℤ)*s.1)

theorem Exact.postpone{P:Prefix}{h e:ℕ→ℤ}(hp:Exact P h)
  (he:∀n,e n=if q≤n then h (n-q) else 0):
  Exact (Fast.postpone P q) e:=by
 intro n
 simp only[Fast.postpone,he]
 by_cases hn:q≤n
 · rw[if_pos hn,show n+1-q=n-q+1 by omega]
   obtain⟨h₁,h₂⟩:=hp (n-q)
   rw[Nat.cast_sub hn] at h₂
   exact⟨h₁,by linear_combination h₂+(q:ℤ)*h₁⟩
 rw[if_neg hn,show n+1-q=n-q by omega]
 simp

def subtract(P Q:Prefix):Prefix:=fun n=>
 let s:=P n
 let t:=Q n
 (s.1-t.1,s.2-t.2)

theorem Exact.sub{P Q:Prefix}{h e:ℕ→ℤ}(hp:Exact P h)(hq:Exact Q e):
  Exact (subtract P Q) (fun n=>h n-e n):=by
 intro n
 simp only[subtract]
 constructor
 · linear_combination (hp n).1-(hq n).1
 · linear_combination (hp n).2-(hq n).2

def omitted(a w z q:ℕ):Prefix:=
 if 3*(z+1)≤w then postpone (core (a-(z+1)) (w-3*(z+1)) 0) (q+3*(z+1))
 else fun _=>(0,0)

theorem omitted_exact(ha:w≤a)(z q:ℕ):
  Exact (omitted a w z q) (OrdinaryOrder.excess a w z q):=by
 unfold omitted
 split
 · rename_i hz
   apply(core_exact (by omega:w-3*(z+1)≤a-(z+1)) 0).postpone
   intro n
   by_cases hn:q+3*(z+1)≤n <;>
    simp[OrdinaryOrder.excess,hz,hn,FiveOrder.value,FiveOrder.lost,PairOrder.drop3,plainEval]
 rename_i hz
 intro n
 simp[OrdinaryOrder.excess,hz]


def side(a w z y q:ℕ):Prefix:=
 subtract (postpone (core a w y) q) (omitted a w z q)

theorem side_exact(ha:w≤a)(z y q:ℕ):
  Exact (side a w z y q) (OrdinaryOrder.rate a w z y q):=by
 have h:Exact (postpone (core a w y) q) (FiveOrder.value a w y q):=by
  apply(core_exact ha y).postpone
  intro n
  by_cases hn:q≤n<;>simp[FiveOrder.value,FiveOrder.lost,plainEval,hn]
 exact h.sub (omitted_exact ha z q)

def book(a w z b u t q y g:ℕ):Prefix:=
 subtract (side a w z y 0) (side (a-b) (w-u) (z-t) (y+g-u) q)

theorem book_exact(ha:w≤a)(ha':w-u≤a-b)(z t q y g:ℕ):
  Exact (book a w z b u t q y g) (OrdinaryOrder.plan a w z b u t q y g).eval:=
 (side_exact ha z y 0).sub (side_exact ha' (z-t) (y+g-u) q)


end Aster71.SlopeTrim.Fast
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
open Finset
noncomputable section
namespace Aster71.SlopeTrim.Fast
open Finset Swell Step14
variable{s t w z u i j x y q n c d k:ℕ}
 {P p:Prefix}{f g R:ℕ→ℕ}{xs:List Node}{A B:ℤ}
def Sound(p:Prefix)(g:ℕ→ℕ):Prop:=Exact p (fun n=>6*(g n:ℤ))

theorem sound_book{a b y g t:ℕ}(ha:w≤a)(ha':w-u≤a-b)
  (h:(OrdinaryOrder.plan a w z b u t q y g).Sound f):
  Sound (book a w z b u t q y g) f:=by
 have he:=book_exact ha ha' z t q y g
 rwa[show(OrdinaryOrder.plan a w z b u t q y g).eval=fun n=>6*(f n:ℤ) from
  funext h.clear] at he

/-- A telescoping identity for any affine tariff. -/
theorem total(h:Sound p g)(hs:s≤t)(A B:ℤ):
  (155520:ℤ)*(∑k∈Ico s t,(g k:ℤ)*(A+B*k)) =
  A*((p t).1-(p s).1)+B*((p t).2-(p s).2):=by
 let F:=fun n=>A*(p n).1+B*(p n).2
 have ht: ∑n∈Ico s t,(F (n+1)-F n)=F t-F s:=by
  rw[sum_Ico_eq_sum_range]
  have hr:=sum_range_sub (fun i=>F (s+i)) (t-s)
  simpa only[Nat.add_assoc,Nat.add_sub_of_le hs,Nat.add_zero] using hr
 rw[mul_sum]
 refine(sum_congr rfl ?_).trans (ht.trans ?_)
 · intro n _
   obtain⟨h₁,h₂⟩:=h n
   simp only[factor] at h₁ h₂
   dsimp only[F]
   linear_combination -A*h₁-B*h₂
 dsimp only[F]
 ring

def piece(p:Prefix)(t:ℕ)(A B:ℤ)(d s:ℕ):Option ℕ:=
 if s<t then
  let r:=p t
  let l:=p s
  some ((A*(r.1-l.1)+B*(r.2-l.2)).toNat/(155520*d))
 else some 0

theorem piece_sound(h:Sound p g)(hd:0<d)(hc:piece p t A B d s=some c)
  (hm:∀k∈Ico s t,(R k:ℤ)*↑d≤A+B*k):
  ∑k∈Ico s t,g k*R k≤c:=by
 unfold piece at hc
 split at hc
 · rename_i hs
   cases hc
   apply(Nat.le_div_iff_mul_le (by omega:0<155520*d)).mpr
   apply Int.ofNat_le.mp
   refine le_trans ?_ (Int.self_le_toNat _)
   rw[←total h hs.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum,Nat.cast_ofNat]
   refine sum_le_sum fun k hk=> ?_
   rw[Nat.cast_mul]
   have hx:=mul_le_mul_of_nonneg_left (hm k hk) (Nat.cast_nonneg (α:=ℤ) (g k))
   linear_combination 155520*hx
 rename_i hs
 rw[Ico_eq_empty_of_le (by omega:t≤s),sum_empty]
 exact Nat.zero_le _

def fixed(p:Prefix)(s t x:ℕ):=piece p t x 0 1 s

theorem fixed_sound(h:Sound p g)(hh:fixed p s t x=some c):
  (∑k∈Ico s t,g k*x)≤c:=by
 refine piece_sound h (by decide:0<1) hh (R:=fun _=>x) ?_
 intro k hk
 simp


def chord(P:Prefix)(s t q d i x j y:ℕ):=
 let a:=min t (max s ((i*d+q-1)/q))
 let den:=(j-i)*d
 let b:=y-x
 RowPlan.add (fixed P s a x) (piece P t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a)

theorem chord_sound(h:Sound P g)(hs:s≤t)(hi:i<j)(hq:0<q)(hd:0<d)
  (hh:chord P s t q d i x j y=some c):
  (∑k∈Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s ((i*d+q-1)/q))
 obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (piece_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
 · refine le_trans (le_of_eq ?_) (fixed_sound h hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   have hh:¬i≤q*k/d:=by
    rw[←RowPlan.threshold hq hd]
    try dsimp only[a] at hk
    omega
   simp[show q*k/d-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤q*k/d:=by rw[←RowPlan.threshold hq hd];dsimp only[a] at hk;omega
 have hb:(↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(q*k/d-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
 have hc:(↑(q*k/d):ℤ)*d≤ ↑q*k:=by exact_mod_cast Nat.div_mul_le_self (q*k) d
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add,Nat.cast_mul]
 have h₁:=mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
 have h₂:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
 linear_combination h₁+h₂

def scaled(P:Prefix)(w u q s i x:ℕ):List Node→Option ℕ
 | []=>fixed P s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (stop w u q j)
  if i<j then RowPlan.add (chord P s r q (6*radius u) i x j y) (scaled P w u q r j y xs) else none

theorem scaled_sound(h:Sound P g)(hs:s≤w+1)(hq:0<q)
  (hh:scaled P w u q s i x xs=some c):
  (∑k∈Ico s (w+1),g k*bdr u q i x xs k)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[bdr,march]
  exact fixed_sound h hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[scaled] at hh
  split at hh
  · rename_i hi
    let r:=max s (stop w u q j)
    obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    have hd:0<6*radius u:=by unfold radius;split<;>decide
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (chord_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      have ht':=(stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only[r] at hk;omega)
      rw[bdr,march,ite_eq_left ht']
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    have ht':=mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only[r] at hk;omega)
    rw[bdr,march,ite_eq_right ht',bdr]
  contradiction


def offsetChord(p:Prefix)(z s t i x j y:ℕ):=
 let a:=min t (max s (i-z))
 let d:=j-i
 let b:=y-x
 RowPlan.add (fixed p s a x)
  (piece p t ((x:ℤ)*d+((z:ℤ)-i)*b) b d a)

theorem offsetChord_sound(h:Sound p f)(hs:s≤t)(hi:i<j)
  (hh:offsetChord p z s t i x j y=some c):
  (∑k∈Ico s t,f k*(x+(k+z-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s (i-z))
 obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add (le_trans (le_of_eq ?_) (fixed_sound h hm))
  (piece_sound h (by omega:0<j-i) hn ?_)
 · refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   try dsimp only[a] at hk
   simp[show k+z-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤k+z:=by dsimp only[a] at hk;omega
 have hb:(↑((k+z-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(k+z-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((k+z-i)*(y-x)) (j-i)
 rw[Nat.cast_sub hi',Nat.cast_add] at hb
 rw[Nat.cast_add]
 linear_combination hb

def offsetSum(p:Prefix)(z w s i x:ℕ):List Node→Option ℕ
 | []=>fixed p s (w+1) x
 | ⟨j,y⟩ :: xs=>
  let r:=max s (min (w+1) (j+1-z))
  if i<j then RowPlan.add (offsetChord p z s r i x j y) (offsetSum p z w r j y xs)
  else none

theorem offsetSum_sound(h:Sound p f)(hs:s≤w+1)
  (hh:offsetSum p z w s i x xs=some c):
  (∑k∈Ico s (w+1),f k*march (k+z) i x xs)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[march]
  exact fixed_sound h hh
 | cons a xs ih=>
  rcases a with ⟨j,y⟩
  rw[offsetSum] at hh
  split at hh
  · rename_i hi
    let r:=max s (min (w+1) (j+1-z))
    obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (offsetChord_sound h ha hi hm))
     (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      try dsimp only[r] at hk
      rw[march,ite_eq_left (by omega:k+z≤j)]
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    try dsimp only[r] at hk
    rw[march,ite_eq_right (by omega:¬k+z≤j)]
  contradiction


open OrdinaryOrder (pivot before beyond ramp)

def tally(x:Nodes)(p:Prefix)(w z u t q:ℕ):=
 if u=8∧t=2 then
  let k:=pivot w z q
  RowPlan.add (scaled p k 8 q 0 0 x.origin x.rest)
   (offsetSum p z w (k+1) 0 x.origin x.rest)
 else scaled p w u q 0 0 x.origin x.rest

def test(x:Nodes)(p:Prefix)(w z u t q c:ℕ):Bool:=
 match tally x p w z u t q with
 | some v=>decide (v≤c)
 | none=>false

theorem bound{x:Nodes}(hs:Sound p f)(hq:0<q)
  (hc:test x p w z u t q c=true):
  ∑n∈range (w+1),f n*march (ramp z u t q n) 0 x.origin x.rest≤c:=by
 unfold test at hc
 split at hc
 · rename_i v hv
   rw[decide_eq_true_eq] at hc
   refine le_trans ?_ hc
   rw[range_eq_Ico]
   rw[tally] at hv
   split at hv
   · rename_i h
     obtain⟨l,r,hl,hr,rfl⟩:=RowPlan.add_some hv
     have hp:pivot w z q+1≤w+1:=by unfold pivot;split<;>omega
     rw[←sum_Ico_consecutive _ (Nat.zero_le _) hp]
     refine add_le_add
      (le_trans (le_of_eq ?_) (scaled_sound hs (Nat.zero_le _) hq hl))
      (le_trans (le_of_eq ?_) (offsetSum_sound hs hp hr))
     · refine sum_congr rfl fun n hn=> ?_
       have hk:=before (Nat.le_of_lt_succ (mem_Ico.mp hn).2)
       rw[ramp,if_pos h,min_eq_left hk]
       rfl
     refine sum_congr rfl fun n hn=> ?_
     rw[mem_Ico] at hn
     rw[ramp,if_pos h,min_eq_right (beyond (by omega:pivot w z q<n) (by omega))]
   · rename_i h
     simp only[ramp,if_neg h]
     exact scaled_sound hs (Nat.zero_le _) hq hv
 contradiction

end Aster71.SlopeTrim.Fast
end
