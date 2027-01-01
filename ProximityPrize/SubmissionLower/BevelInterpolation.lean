import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Arc014
import ProximityPrize.SubmissionLower.JetFacet
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
/-! Control the error term from truncating the last jet. -/
namespace Aster71.Trim
open Finset
open scoped Classical
variable{N a b c d i j k m n p r s t v w x y z:ℕ}
def series(p N:ℕ)(f:ℕ→ℕ)(x:ℕ):ℕ:=
 ∑i∈range N,f (x-p*i)
theorem series_zero{f:ℕ→ℕ}(h:f 0=0)(p N:ℕ):
  series p N f 0=0:=by
 simp[series,h]
theorem series_est{f:ℕ→ℕ}(hz:f 0=0)
  (hb:∀x,c*f x≤(x+s)^n)
  (hd:∀t,t^(n+1)+((n+1)*p)*t^n≤(t+p)^(n+1))(N x:ℕ):
  (((n+1)*p)*c)*series p N f x≤(x+s+p)^(n+1):=by
 induction N generalizing x with
 | zero=>simp[series]
 | succ N ih=>
  have hh:series p (N+1) f x=series p N f (x-p)+f x:=by
   unfold series
   rw[sum_range_succ']
   simp only[Nat.mul_succ,Nat.mul_zero,Nat.sub_zero]
   refine congrArg (· + f x) (sum_congr rfl fun i _=> ?_)
   rw[Nat.add_comm (p*i),Nat.sub_sub]
  have he:(((n+1)*p)*c)*series p N f (x-p)≤(x+s)^(n+1):=by
   by_cases h:p≤x
   · simpa only[show x-p+s+p=x+s by omega] using ih (x-p)
   · rw[Nat.sub_eq_zero_of_le (by omega:x≤p),series_zero hz,mul_zero]
     exact Nat.zero_le _
  rw[hh,Nat.mul_add,Nat.mul_assoc _ c (f x)]
  exact(Nat.add_le_add he (Nat.mul_le_mul_left _ (hb x))).trans (hd (x+s))
def correction(R k x:ℕ):ℕ:=
 ∑e∈range (k+1), ∑r∈range (R+1), ∑y∈range (R+1),
  ∑z∈range (R+1),
   let u:=R-(3*r+2*y+2*z)
   let h:=x-(2*e+4*r+3*y+z)
   if 3*r+2*y+2*z≤R then h+(if 0<u then h-2*u else 0) else 0
theorem series_four(n k x:ℕ):
  2880*series 2 k (series 4 n (series 3 n (series 1 n id))) x≤(x+10)^5:=by
 have h₁ (x:ℕ):2*series 1 n id x≤(x+1)^2:=by
  simpa using series_est (p:=1) (n:=1) (s:=0) (c:=1) (f:=id) rfl
   (fun _=>by simp) (fun t=>by ring_nf;omega) n x
 have h₂ (x:ℕ):18*series 3 n (series 1 n id) x≤(x+4)^3:=by
  simpa only[Nat.add_assoc] using series_est (p:=3) (series_zero rfl 1 n) h₁
   (fun t=>by ring_nf;omega) n x
 have h₃ (x:ℕ):288*series 4 n (series 3 n (series 1 n id)) x≤(x+8)^4:=by
  simpa only[Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero rfl 1 n) 3 n) h₂
   (fun t=>by ring_nf;omega) n x
 simpa only[Nat.add_assoc] using series_est (p:=2)
  (series_zero (series_zero (series_zero rfl 1 n) 3 n) 4 n) h₃
  (fun t=>by ring_nf;omega) k x
def error(x:ℕ):=(x+10)^5/1440
theorem correction_le(R k x:ℕ):correction R k x≤error x:=by
 have h:correction R k x ≤
   2*series 2 (k+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) id))) x:=by
  simp only[series,correction,mul_sum,id_eq,one_mul]
  refine sum_le_sum fun e _=>sum_le_sum fun r _=>
   sum_le_sum fun y _=>sum_le_sum fun z _=> ?_
  split_ifs<;>omega
 rw[error,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
 have:=series_four (R+1) (k+1) x
 omega
end Aster71.Trim
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
/-! Exact extra rank for one row of the restricted box. -/
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def cut(b c s e:ℕ):=Tickets.limit b c s e
def raw(b c s:ℕ):=min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def first(v u m a n j:ℕ):=
 if v<j∧j≤u then m+1-j-(j+2)/3-(m+n-j-a) else 0
def extra(v e w:ℕ):ℕ:=
 ∑i∈range (w+1), ∑j∈range (w+1),
  if j≤v∧2*i+e<j∧j≤3*i then 1 else 0
theorem card_interval{N A B:ℕ}(hb:B≤N):
  (∑i∈range N,if A≤ i∧i<B then 1 else 0)=B-A:=by
 rw[←sum_filter]
 have h:(range N).filter (fun i=>A≤ i∧i<B)=Ico A B:=by
  ext i
  rw[mem_filter,mem_range,mem_Ico]
  omega
 rw[h]
 simp
theorem each_unit(hu:u≤w)(hv:v≤u)(e i m:ℕ):
  m-(i+min (min (3*i) (2*i+e)) v) =
  m-(i+min (3*i) u) +
   (∑j∈range (w+1),if v<j∧j≤u∧j≤3*i∧j+i≤ m then 1 else 0) +
   (∑j∈range (w+1),if j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m then 1 else 0):=by
 have h₁:=card_interval (N:=w+1) (A:=v+1)
  (B:=min u (min (3*i) (m-i))+1) (by omega)
 have h₂:=card_interval (N:=w+1) (A:=2*i+e+1)
  (B:=min v (min (3*i) (m-i))+1) (by omega)
 have t₁ (j:ℕ):(v<j∧j≤u∧j≤3*i∧j+i≤ m)↔
   v+1≤j∧j< min u (min (3*i) (m-i))+1:=by omega
 have t₂ (j:ℕ):(j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m)↔
   2*i+e+1≤j∧j< min v (min (3*i) (m-i))+1:=by omega
 simp only[t₁,t₂,h₁,h₂]
 omega
theorem first_sum(hn:n≤w)(ha:2*w≤a)(hm:4*w≤3*m)
  (hu:u≤w)(v j:ℕ):
  (∑i∈range (a+1-n),if v<j∧j≤u∧j≤3*i∧j+i≤ m then 1 else 0) =
  first v u m a n j:=by
 by_cases h:v<j∧j≤u
 · have hu':=card_interval (N:=a+1-n) (A:=(j+2)/3) (B:=min (a+1-n) (m+1-j))
    (by omega)
   have hi:(∑i∈range (a+1-n),if v<j∧j≤u∧j≤3*i∧j+i≤ m then 1 else 0) =
     min (a+1-n) (m+1-j)-(j+2)/3:=by
    rw[←hu']
    refine sum_congr rfl fun i ih=> ?_
    rw[mem_range] at ih
    split_ifs<;>omega
   rw[hi,first,ite_eq_left h]
   omega
 · rw[first,ite_eq_right h]
   refine sum_eq_zero fun i _=> ?_
   split<;>omega
theorem last_sum(hn:n≤w)(ha:2*w≤a)(hm:3*v≤2*m+e)
  (hv:v≤w):
  (∑i∈range (a+1-n), ∑j∈range (w+1),
   if j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m then 1 else 0)=extra v e w:=by
 unfold extra
 have hx:range (w+1)⊆range (a+1-n):=range_mono (by omega)
 rw[←sum_subset hx]
 · refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
   split_ifs<;>omega
 · intro i _ hi
   rw[mem_range] at hi
   refine sum_eq_zero fun j _=> ?_
   split<;>omega
theorem row(hW:b+2*c+3*d+s=w)(ha:2*w≤a)
  (hm:4*w≤3*m)(ht:3*w≤2*m+k)(hk:d≤k):
  (∑i∈range (a+1-(b+c+d)),Tickets.fee w k m i b c d) =
  (∑i∈range (a+1-(b+c+d)),Tickets.fee w w m i b c d) +
  (∑j∈range (w+1),first (cut b c s (k-d)) (raw b c s) m a (b+c+d) j) +
  extra (cut b c s (k-d)) (k-d) w:=by
 have hu:raw b c s≤w:=by unfold raw;omega
 have hv:cut b c s (k-d)≤raw b c s:=by unfold cut raw Tickets.limit;omega
 have hw:3*cut b c s (k-d)≤2*m+(k-d):=by unfold cut Tickets.limit;omega
 have hn:b+c+d≤w:=by omega
 have h (i:ℕ):Tickets.fee w k m i b c d =
   Tickets.fee w w m i b c d +
   (∑j∈range (w+1),if cut b c s (k-d)<j∧j≤raw b c s∧j≤3*i∧j+i≤m then 1 else 0) +
   (∑j∈range (w+1),if j≤cut b c s (k-d)∧2*i+(k-d)<j∧j≤3*i∧j+i≤m then 1 else 0):=by
  rw[Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*d≤w by omega)]
  unfold Tickets.saved Tickets.gain
  simp only[Koala73.Pivot7101.gap,show w-(b+2*c+3*d)=s by omega]
  exact each_unit hu hv (k-d) i m
 simp_rw [h]
 rw[sum_add_distrib,sum_add_distrib,last_sum hn ha hw (hv.trans hu)]
 congr 1
 congr 1
 rw[sum_comm]
 exact sum_congr rfl fun _ _=>first_sum hn ha hm hu _ _
end Aster71.Trim
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
/-! Parameterize the losses imposed by the upper bound on the last exponent. -/
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def cells(R:ℕ):=face R 0 3 2 2 1
theorem cells_mem{R:ℕ}:(r,y,z,u)∈cells R↔3*r+2*y+2*z+u=R:=by
 rw[cells,mem_face (by decide) (by decide) (by decide) (by decide)]
 simp[high]
def hit(W e:ℕ):=(cube W).filter fun x=>x.1+2*x.2.1+x.2.2.1=W ∧
 cut x.1 x.2.1 x.2.2.1 e<x.2.2.2∧x.2.2.2≤raw x.1 x.2.1 x.2.2.1
theorem hit_mem:(b,c,s,j)∈hit w e↔
  b+2*c+s=w∧cut b c s e<j∧j≤raw b c s:=by
 simp only[hit,mem_filter,cube,mem_product,mem_range]
 unfold raw
 omega
def pos(R:ℕ):=(cells R).filter fun x=>0<x.2.2.2
def front(W e:ℕ):=(hit W e).filter fun x=>x.2.2.2≤x.2.2.1+x.1
def back(W e:ℕ):=(hit W e).filter fun x=>x.2.2.2>x.2.2.1+x.1
def left(e:ℕ):Cell→ Cell
 | (r,y,z,u)=>
  let n:=e+1+r
  (2*n+y+u,z,n+y,3*n+2*y)
def peel(e:ℕ):Cell→ Cell
 | (b,c,s,j)=>(j-2*s-1-e,3*s-j,c,b+s-j)
def right(e:ℕ):Cell→ Cell
 | (r,y,z,u)=>
  let n:=e+1+r
  (2*(n-u)+y,min n u+z,n+u+y,3*n+2*y+(u-n))
def strip(e:ℕ):Cell→ Cell
 | (b,c,s,j)=>
  let q:=j-s-b
  let n:=max q (3*j-4*s-2*b)
  (n-1-e,b-2*(n-q),c-q,max q (2*s-j))
theorem front_iff:(b,c,s,j)∈front w e↔b+2*c+s=w ∧
  j≤s+b∧2*s+e<j∧j≤3*s:=by
 rw[front,mem_filter,hit_mem]
 unfold raw cut Tickets.limit
 dsimp only
 omega
theorem back_iff:(b,c,s,j)∈back w e↔b+2*c+s=w∧s+b<j ∧
  j≤s+b+c∧4*j≤6*s+3*b∧(s+b+e<j∨4*s+2*b+e<3*j):=by
 rw[back,mem_filter,hit_mem]
 unfold raw cut Tickets.limit
 dsimp only
 omega
theorem valid_left(hx:(r,y,z,u)∈cells w)(e:ℕ):
  left e (r,y,z,u)∈front (3*e+w+3) e:=by
 rw[cells_mem] at hx
 simp only[left,front_iff]
 omega
theorem valid_peel(hx:(b,c,s,j)∈front (3*e+w+3) e):
  peel e (b,c,s,j)∈cells w∧left e (peel e (b,c,s,j))=(b,c,s,j):=by
 rw[front_iff] at hx
 simp only[left,peel,cells_mem,Prod.mk.injEq,true_and]
 omega
theorem right_hi(hu:e+1+r≤u):
  right e (r,y,z,u)=(y,e+1+r+z,e+1+r+u+y,2*(e+1+r)+2*y+u):=by
 simp only[right,Prod.mk.injEq,true_and];omega
theorem right_lo(hu:u≤e+1+r):
  right e (r,y,z,u)=(2*(e+1+r-u)+y,u+z,e+1+r+u+y,3*(e+1+r)+2*y):=by
 simp only[right,Prod.mk.injEq,true_and];omega
theorem valid_right(hx:(r,y,z,u)∈pos w)(e:ℕ):
  right e (r,y,z,u)∈back (3*e+w+3) e:=by
 simp only[pos,mem_filter,cells_mem] at hx
 rcases le_total (e+1+r) u with h|h
 · rw[right_hi h,back_iff];omega
 · rw[right_lo h,back_iff];omega
theorem valid_strip(hx:(b,c,s,j)∈back (3*e+w+3) e):
  strip e (b,c,s,j)∈pos w∧right e (strip e (b,c,s,j))=(b,c,s,j):=by
 rw[back_iff] at hx
 by_cases ht:2*j≤3*s+b
 · have hr:strip e (b,c,s,j)=(j-s-b-1-e,b,c-(j-s-b),2*s-j):=by
    simp only[strip,Prod.mk.injEq,true_and]
    rw[max_eq_left (show 3*j-4*s-2*b≤j-s-b by omega)]
    omega
   rw[hr,right_hi (by omega)]
   simp only[pos,mem_filter,cells_mem,Prod.mk.injEq,true_and]
   omega
 · have hr:strip e (b,c,s,j)=(3*j-4*s-2*b-1-e,6*s+3*b-4*j,c-(j-s-b),j-s-b):=by
    simp only[strip,Prod.mk.injEq,true_and]
    rw[max_eq_right (show j-s-b≤3*j-4*s-2*b by omega)]
    omega
   rw[hr,right_lo (by omega)]
   simp only[pos,mem_filter,cells_mem,Prod.mk.injEq]
   omega
theorem retract(e r y z u:ℕ):strip e (right e (r,y,z,u))=(r,y,z,u):=by
 rcases le_total (e+1+r) u with h|h
 · rw[right_hi h]
   simp only[strip,Prod.mk.injEq]
   omega
 · rw[right_lo h]
   simp only[strip,Prod.mk.injEq]
   omega
theorem split_hit(w e:ℕ)(f:Cell→ℤ):
  ∑x∈hit (3*e+w+3) e,f x =
   (∑x∈cells w,f (left e x)) + ∑x∈pos w,f (right e x):=by
 let A:=hit (3*e+w+3) e
 have he:(∑x∈front (3*e+w+3) e,f x) + ∑x∈back (3*e+w+3) e,f x =
   ∑x∈A,f x:=by
  simpa only[front,back,not_le] using
   sum_filter_add_sum_filter_not A (fun x=>x.2.2.2≤x.2.2.1+x.1) f
 rw[←he]
 apply congrArg₂ (· + ·)
 · symm
   refine sum_nbij' (left e) (peel e) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
   · rintro ⟨i,j,h,l⟩ hi
     exact valid_left hi _
   · rintro ⟨i,j,h,l⟩ hi
     exact(valid_peel hi).1
   · rintro ⟨i,j,h,l⟩ _
     simp only[left,peel,Prod.mk.injEq,true_and]
     omega
   · rintro ⟨i,j,h,l⟩ hi
     exact(valid_peel hi).2
 · symm
   refine sum_nbij' (right e) (strip e) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
   · rintro ⟨i,j,h,l⟩ hi
     exact valid_right hi _
   · rintro ⟨i,j,h,l⟩ hi
     exact(valid_strip hi).1
   · rintro ⟨i,j,h,l⟩ _
     exact retract e i j h l
   · rintro ⟨i,j,h,l⟩ hi
     exact(valid_strip hi).2
end Aster71.Trim
end
section
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
/-! Split the contribution from the second cutoff into two prisms. -/
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable{b c d e i j k m n r s t u w x y z:ℕ}
abbrev Line:=ℕ×ℕ×ℕ
abbrev Tick:=Line×ℕ×ℕ
abbrev Dot:=Cell×ℕ
def lines(w:ℕ):Finset Line:=
 let a:=range (w+1)
 (a ×ˢ a ×ˢ a).filter fun x=>x.1+2*x.2.1+x.2.2=w
theorem lines_mem:(b,c,s)∈lines w↔b+2*c+s=w:=by
 simp only[lines,mem_filter,mem_product,mem_range];omega
def ticks(w e:ℕ):Finset Tick:=
 let a:=range (w+1)
 (lines w ×ˢ a ×ˢ a).filter fun t=>
  t.2.2≤cut t.1.1 t.1.2.1 t.1.2.2 e∧2*t.2.1+e<t.2.2∧t.2.2≤3*t.2.1
theorem ticks_mem:((b,c,s),i,j)∈ticks w e↔
  b+2*c+s=w∧j≤cut b c s e∧2*i+e<j∧j≤3*i:=by
 rw[ticks,mem_filter,mem_product,mem_product,mem_range,mem_range,lines_mem]
 simp only[cut,Tickets.limit]
 omega
def W(e w:ℕ):=3*e+w+3
def J(e r y:ℕ):=3*e+3+3*r+2*y
def I(e r y:ℕ):=e+1+r+y
def base(e r y:ℕ):=e+(4+3*r)/2+y
def size(e r y:ℕ):=2*e+(3+3*r)/2+y+1
theorem tick_shape:
  ((b,c,s),I e r y,J e r y)∈ticks (W e w) e↔
  b+2*c+s=W e w∧3*r+2*y+c≤w∧3*r+2*y+2*c≤w+e ∧
   base e r y≤ s∧base e r y+3*r+2*y+2*c≤ s+w:=by
 rw[ticks_mem]
 unfold I J W base cut Tickets.limit
 omega
theorem tick_sum(w e:ℕ):
  (∑x∈lines w,extra (cut x.1 x.2.1 x.2.2 e) e w)=(ticks w e).card:=by
 have h:(ticks w e).card= ∑_∈ticks w e,(1:ℕ):=by simp
 rw[h,ticks,sum_filter,sum_product]
 simp only[sum_product,extra]
def sideA(w e:ℕ):=(ticks (W e w) e).filter fun x=>2*x.1.2.1+x.2.2≤W e w
def sideB(w e:ℕ):=(ticks (W e w) e).filter fun x=>W e w<2*x.1.2.1+x.2.2
def countA(e:ℕ)(x:Cell):=size e x.1 x.2.1+x.2.2.2
def countB(e:ℕ)(x:Cell):=if x.2.2.2≤e then size e x.1 x.2.1-2*x.2.2.2 else 0
def prism(a:Finset Cell)(f:Cell→ℕ):Finset Dot:=
 a.biUnion fun x=>({x} ×ˢ range (f x))
theorem prism_mem{a:Finset Cell}{x:Cell}{f:Cell→ℕ}:
  (x,t)∈prism a f↔x∈a∧t<f x:=by
 simp[prism]
theorem prism_card(a:Finset Cell)(f:Cell→ℕ):
  (prism a f).card= ∑x∈a,f x:=by
 rw[prism,card_biUnion]
 · simp
 · intro x _ y _ he
   refine disjoint_left.mpr fun t hx hy=> ?_
   simp only[mem_product,mem_singleton] at hx hy
   exact he (hx.1.symm.trans hy.1)
def paintA(e:ℕ):Dot→Tick
 | ((r,y,z,u),t)=>((size e r y+u-1-t,z,base e r y+t),I e r y,J e r y)
def paintB(e:ℕ):Dot→Tick
 | ((r,y,z,u),t)=>((size e r y-2*u-1-t,z+u,base e r y+u+t),I e r y,J e r y)
def readA(w e:ℕ):Tick→Dot
 | ((_,c,s),i,j)=>
  let r:=j-2*i-e-1
  let y:=3*i-j
  ((r,y,c,W e w-j-2*c),s-base e r y)
def readB(w e:ℕ):Tick→Dot
 | ((_,c,s),i,j)=>
  let r:=j-2*i-e-1
  let y:=3*i-j
  let u:=2*c+j-W e w
  ((r,y,c-u,u),s-base e r y-u)
theorem sideA_mem:
  ((b,c,s),I e r y,J e r y)∈sideA w e↔
   b+2*c+s=W e w∧3*r+2*y+2*c≤w∧base e r y≤s:=by
 simp only[sideA,mem_filter,tick_shape]
 unfold J W
 omega
theorem sideB_mem:
  ((b,c,s),I e r y,J e r y)∈sideB w e↔
   b+2*c+s=W e w∧3*r+2*y+c≤w∧w<3*r+2*y+2*c ∧
   3*r+2*y+2*c≤w+e∧base e r y+3*r+2*y+2*c≤ s+w:=by
 simp only[sideB,mem_filter,tick_shape]
 unfold J W
 omega
theorem tick_param(h:((b,c,s),i,j)∈ticks (W e w) e):
  ∃r y,i=I e r y∧j=J e r y:=by
 rw[ticks_mem] at h
 refine⟨j-2*i-e-1,3*i-j,?_⟩
 unfold I J;omega
end Aster71.Trim
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable{b c d e i j k m n r s t u w x y z:ℕ}
theorem paintA_good(h:((r,y,z,u),t)∈prism (cells w) (countA e)):
  paintA e ((r,y,z,u),t)∈sideA w e∧readA w e (paintA e ((r,y,z,u),t))=((r,y,z,u),t):=by
 simp only[prism_mem,cells_mem,countA] at h
 rw[paintA]
 constructor
 · rw[sideA_mem]
   unfold W base size at *
   omega
 · simp only[readA,I,J,Prod.mk.injEq]
   have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
   have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
   rw[hr,hy]
   unfold W
   simp only[true_and]
   omega
theorem paintB_good(h:((r,y,z,u),t)∈prism (pos w) (countB e)):
  paintB e ((r,y,z,u),t)∈sideB w e∧readB w e (paintB e ((r,y,z,u),t))=((r,y,z,u),t):=by
 simp only[prism_mem,pos,mem_filter,cells_mem,countB] at h
 split at h
 · rw[paintB]
   constructor
   · rw[sideB_mem]
     unfold W base size at *
     omega
   · simp only[readB,I,J,Prod.mk.injEq]
     have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
     have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
     rw[hr,hy]
     unfold W
     simp only[true_and]
     omega
 · omega
theorem readA_good(h:((b,c,s),i,j)∈sideA w e):
  readA w e ((b,c,s),i,j)∈prism (cells w) (countA e) ∧
   paintA e (readA w e ((b,c,s),i,j))=((b,c,s),i,j):=by
 obtain⟨r,y,rfl,rfl⟩:=tick_param (mem_filter.mp h).1
 rw[sideA_mem] at h
 have hr:J e r y-2*I e r y-e-1=r:=by unfold I J;omega
 have hy:3*I e r y-J e r y=y:=by unfold I J;omega
 simp only[readA,hr,hy,prism_mem,cells_mem,countA,paintA,Prod.mk.injEq,and_true,true_and]
 unfold W J base size at *
 omega
theorem readB_good(h:((b,c,s),i,j)∈sideB w e):
  readB w e ((b,c,s),i,j)∈prism (pos w) (countB e) ∧
   paintB e (readB w e ((b,c,s),i,j))=((b,c,s),i,j):=by
 obtain⟨r,y,rfl,rfl⟩:=tick_param (mem_filter.mp h).1
 rw[sideB_mem] at h
 have hr:J e r y-2*I e r y-e-1=r:=by unfold I J;omega
 have hy:3*I e r y-J e r y=y:=by unfold I J;omega
 simp only[readB,hr,hy,prism_mem,pos,mem_filter,cells_mem,countB,paintB,Prod.mk.injEq,and_true]
 unfold W J base size at *
 split<;>omega
theorem extra_split(w e:ℕ):
  (∑x∈lines (W e w),extra (cut x.1 x.2.1 x.2.2 e) e (W e w)) =
  (∑x∈cells w,countA e x) + ∑x∈pos w,countB e x:=by
 rw[tick_sum,←prism_card,←prism_card]
 have hd:(sideA w e).card+(sideB w e).card=(ticks (W e w) e).card:=by
  simpa only[sideA,sideB,not_le] using
   card_filter_add_card_filter_not (s:=ticks (W e w) e)
    (fun x=>2*x.1.2.1+x.2.2≤W e w)
 rw[←hd]
 symm
 apply congrArg₂ (·+·)
 · refine card_nbij' (paintA e) (readA w e) ?_ ?_ ?_ ?_
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(paintA_good hx).1
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(readA_good hx).1
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(paintA_good hx).2
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(readA_good hx).2
 · refine card_nbij' (paintB e) (readB w e) ?_ ?_ ?_ ?_
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(paintB_good hx).1
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(readB_good hx).1
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(paintB_good hx).2
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(readB_good hx).2
end Aster71.Trim
end
end
end
section
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
/-! First moments on an integer slice, encoded using the inherited coefficient operations. -/
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
abbrev SeqZ:=ℕ→ℤ
def part(w i:ℕ)(f:SeqZ):=
 ∑u∈range (w+1),(f u:Series)*rune (i*u) 0
theorem agree_moment(hi:0< i)(w:ℕ)(f:SeqZ):
  Agree w (strand i 0 f) (part w i f):=by
 intro n hn m
 have hp:Past i 0 n m (w+1):=
  Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
 simp only[part,Biv.picked hp,zero_mul,map_sum,pick_int]
theorem marks(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l)
  (w a:ℕ)(f g h p:SeqZ):
  pick w 0 (strand i 0 f*strand j 0 g*strand k 0 h*strand l 0 p*rune a 0) =
   ∑x∈face w a i j k l,f x.1*g x.2.1*h x.2.2.1*p x.2.2.2:=by
 have hh:=((((agree_moment hi w f).mul (agree_moment hj w g)).mul
  (agree_moment hk w h)).mul (agree_moment hl w p)).mul (Agree.self w (rune a 0))
 rw[hh w le_rfl,face,sum_filter]
 have rev (a b c d:Series):a*b*c*d=d*c*b*a:=by ring
 rw[rev (part w i f) (part w j g) (part w k h) (part w l p)]
 simp only[part,sum_mul,mul_sum,map_sum,cube,sum_product,high]
 refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>
  sum_congr rfl fun e _=> ?_
 have regroup (v u t s:ℤ) (A B C D:Series):
   (s*D)*(t*C)*(u*B)*(v*A)*rune a 0=v*(u*(t*(s*(rune a 0*(A*B*C*D))))):=by ring
 rw[regroup,pick_int,pick_int,pick_int,pick_int]
 simp only[rune_mul,Nat.zero_add,pick_rune,and_true,Nat.add_assoc]
 split<;>ring
def unitZ:SeqZ:=fun _=>1
def natZ:SeqZ:=fun n=>n
def G(i:ℕ):=geo i 0
def R(i:ℕ):=rune i 0
def M(i:ℕ):=R i*(G i)^2
theorem seq_one(i:ℕ):strand i 0 unitZ=G i:=rfl
theorem seq_nat(hi:0< i):strand i 0 natZ=M i:=by
 have h:=strand_step (i:=i) (j:=0) (by omega) natZ
 have he:(fun x=>natZ (x+1))=(fun x=>natZ x+unitZ x):=by
  funext x;simp[natZ,unitZ]
 rw[he,strand_plus,seq_one,show natZ 0=0 by rfl,Int.cast_zero,zero_add] at h
 have hg:G i*(1-R i)=1:=geo_inv (by omega)
 change _=(_+_)*R i at h
 have hn:strand i 0 natZ*(1-R i)=G i*R i:=by
  rw[mul_sub,mul_one,sub_eq_iff_eq_add]
  rw[add_mul] at h
  exact h.trans (add_comm _ _)
 rw[M,←mul_one (strand i 0 natZ),←hg,mul_comm (G i),←mul_assoc,hn]
 ring
end Aster71.Trim
end
end
noncomputable section
namespace Aster71.Trim
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
open Finset Biv
open scoped Classical
section
variable{i j n k:ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
section
theorem R_add(i j:ℕ):R (i+j)=R i*R j:=by
 rw[R,R,R,rune_mul,Nat.zero_add]
theorem R_pow(i n:ℕ):R (i*n)=R i^n:=by
 rw[R,R,rune_pow,Nat.zero_mul]
theorem G_inv(h:0< i):G i*(1-R i)=1:=geo_inv (by omega)
theorem solve_seq{F A:Series}(hk:0<k)(h:F=A+F*R k):F=A*G k:=by
 have hf:F*(1-R k)=A:=by rw[mul_sub,mul_one,sub_eq_iff_eq_add];exact h
 calc
  _=F*(G k*(1-R k)):=by rw[G_inv hk,mul_one]
  _=_:=by rw[←hf];ring
theorem seq_two(hi:0< i)(f:SeqZ)(c:ℤ)(hf:∀x,f (x+2)=f x+c):
  strand i 0 f=(f 0+f 1*R i+c*G i*R (i*2))*G (i*2):=by
 apply solve_seq (by omega)
 have a:=strand_step (j:=0) (i:=i) (by omega) f
 have b:=strand_step (j:=0) (i:=i) (by omega) (fun t=>f (t+1))
 have hl:(fun t=>f (t+1+1))=fun t=>f t+c*unitZ t:=by
  funext t
  simp only[unitZ,mul_one];exact hf t
 rw[hl,strand_plus,strand_scale,seq_one] at b
 rw[b] at a
 rw[R_pow]
 unfold R
 linear_combination a
theorem seq_three(hi:0< i)(f:SeqZ)(c:ℤ)(hf:∀x,f (x+3)=f x+c):
  strand i 0 f=(f 0+f 1*R i+f 2*R (i*2)+c*G i*R (i*3))*G (i*3):=by
 apply solve_seq (by omega)
 have a:=strand_step (j:=0) (i:=i) (by omega) f
 have b:=strand_step (j:=0) (i:=i) (by omega) (fun t=>f (t+1))
 have d:=strand_step (j:=0) (i:=i) (by omega) (fun t=>f (t+1+1))
 have hl:(fun t=>f (t+1+1+1))=fun t=>f t+c*unitZ t:=by
  funext t
  simp only[unitZ,mul_one];exact hf t
 rw[hl,strand_plus,strand_scale,seq_one] at d
 rw[d] at b
 rw[b] at a
 rw[R_pow,R_pow]
 unfold R
 linear_combination a
def leftWeight:SeqZ:=fun r=>((1+3*r)/2:ℕ)
def hWeight:SeqZ:=fun r=>((5*r)/2:ℕ)
def yWeight:SeqZ:=fun y=>((5*y+2)/3:ℕ)
def f0:SeqZ:=fun t=>((t+3)/3:ℕ)
def f1:SeqZ:=fun t=>((t+2)/3:ℕ)
def f2:SeqZ:=fun t=>((t+1)/3:ℕ)
def oneMod(u:ℕ):SeqZ:=fun t=>if t%3=u then 1 else 0
theorem weights(y t:ℕ):
  (((2*y+t+3)/3:ℕ):ℤ)-((2*y+2)/3:ℕ) =
   oneMod 0 y*f0 t+oneMod 1 y*f1 t+oneMod 2 y*f2 t:=by
 unfold oneMod f0 f1 f2
 split_ifs<;>simp only[one_mul,zero_mul]<;>omega
end
section
theorem seq_leftWeight:
  strand 3 0 leftWeight=(2*R 3+3*G 3*R 6)*G 6:=by
 rw[seq_two Dp leftWeight 3 (fun x=>by unfold leftWeight;omega)]
 norm_num[leftWeight]
theorem seq_hWeight:
  strand 3 0 hWeight=(2*R 3+5*G 3*R 6)*G 6:=by
 rw[seq_two Dp hWeight 5 (fun x=>by unfold hWeight;omega)]
 norm_num[hWeight]
theorem seq_yWeight:
  strand 2 0 yWeight=(2*R 2+4*R 4+5*G 2*R 6)*G 6:=by
 rw[seq_three Dp yWeight 5 (fun x=>by unfold yWeight;omega)]
 norm_num[yWeight]
theorem seq_f0:
  strand 1 0 f0=(1+R 1+R 2+G 1*R 3)*G 3:=by
 rw[seq_three Dp f0 1 (fun x=>by unfold f0;omega)]
 norm_num[f0]
theorem seq_f1:
  strand 1 0 f1=(R 1+R 2+G 1*R 3)*G 3:=by
 rw[seq_three Dp f1 1 (fun x=>by unfold f1;omega)]
 norm_num[f1]
theorem seq_f2:
  strand 1 0 f2=(R 2+G 1*R 3)*G 3:=by
 rw[seq_three Dp f2 1 (fun x=>by unfold f2;omega)]
 norm_num[f2]
theorem seq_oneMod0:
  strand 2 0 (oneMod 0)=(1)*G 6:=by
 rw[seq_three Dp (oneMod 0) 0 (fun x=>by unfold oneMod;simp)]
 norm_num[oneMod]
theorem seq_oneMod1:
  strand 2 0 (oneMod 1)=(R 2)*G 6:=by
 rw[seq_three Dp (oneMod 1) 0 (fun x=>by unfold oneMod;simp)]
 norm_num[oneMod]
theorem seq_oneMod2:
  strand 2 0 (oneMod 2)=(R 4)*G 6:=by
 rw[seq_three Dp (oneMod 2) 0 (fun x=>by unfold oneMod;simp)]
 norm_num[oneMod]
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
def NX:Series:=G 1*G 2*G 3*G 1
def YX:Series:=
 M 1*G 2*G 3*G 1+G 1*M 2*G 3*G 1+2*(G 1*G 2*M 3*G 1)
def AX:Series:=
 strand 3 0 hWeight*G 2*G 2*G 1 +
 G 3*strand 2 0 yWeight*G 2*G 1
def BX:Series:=(G 3*G 2*G 2*M 1)
def CX:Series:=
 strand 3 0 leftWeight*G 2*G 2*G 1+G 3*M 2*G 2*G 1 -
  2*(G 3*G 2*G 2*M 1)
def DX:Series:=
 G 4*G 2*G 2*M 1+G 4*G 2*G 2*G 1 +
 G 4*strand 2 0 (oneMod 0)*G 2*strand 1 0 f0 +
 G 4*strand 2 0 (oneMod 1)*G 2*strand 1 0 f1 +
 G 4*strand 2 0 (oneMod 2)*G 2*strand 1 0 f2
theorem invOfG(i:ℕ)(hi:0< i):
  G i*(1-R 1^i)=1:=by
 rw[←R_pow,one_mul,G_inv hi]
theorem generated{i n:ℕ}{q:Series}(hn:0<n)(h:0< i)(he:(1-R 1^i)*q=1-R 1^n):
  G i=q*G n:=by
 rw[←mul_one (G i),←invOfG n hn,←he]
 calc
  _=(G i*(1-R 1^i))*(q*G n):=by ring
  _=_:=by rw[invOfG i h,one_mul]
theorem R_eq(j:ℕ):R j=R 1^j:=by rw[←R_pow,one_mul]
theorem oneTwo:G 1=(1+R 1)*G 2:=generated Dp Dp (by ring)
theorem twoSix:G 2=(1+R 1^2+R 1^4)*G 6:=generated Dp Dp (by ring)
theorem threeSix:G 3=(1+R 1^3)*G 6:=generated Dp Dp (by ring)
theorem width_total:G 3*G 2*G 2*G 1*(1+R 1)=NX:=by
 unfold NX
 rw[oneTwo]
 ring
theorem hw:strand 3 0 hWeight=(2*R 1^3+3*R 1^6)*G 3*G 6:=by
 rw[seq_hWeight,R_eq 3,R_eq 6]
 linear_combination -2*R 1^3*G 6*invOfG 3 Dp
theorem yw:strand 2 0 yWeight=(2*R 1^2+2*R 1^4+R 1^6)*G 2*G 6:=by
 rw[seq_yWeight,R_eq 2,R_eq 4,R_eq 6]
 linear_combination -(2*R 1^2+4*R 1^4)*G 6*invOfG 2 Dp
def meanY:Series:=
  (2*R 1^3+4*R 1^6+2*R 1^2+2*R 1^4)*G 6+R 1*G 2
theorem moment_total:AX*(1+R 1)+BX=YX:=by
 calc
  _=NX*meanY:=by
   unfold AX BX NX meanY M
   rw[hw,yw,oneTwo]
   ring
  _=NX*(R 1*G 1+R 1^2*G 2+2*R 1^3*G 3):=by
   unfold meanY
   rw[oneTwo,twoSix,threeSix]
   ring
  _=YX:=by
   unfold NX YX M
   rw[R_eq 2,R_eq 3]
   ring
theorem lw:strand 3 0 leftWeight=(2*R 1^3+R 1^6)*G 3*G 6:=by
 rw[seq_leftWeight,R_eq 3,R_eq 6]
 linear_combination -2*R 1^3*G 6*invOfG 3 Dp
theorem fz:strand 1 0 f0=G 1*G 3:=by
 rw[seq_f0,R_eq 2,R_eq 3]
 linear_combination -(1+R 1+R 1^2)*G 3*invOfG 1 Dp
theorem fo:strand 1 0 f1=R 1*G 1*G 3:=by
 rw[seq_f1,R_eq 2,R_eq 3]
 linear_combination -(R 1+R 1^2)*G 3*invOfG 1 Dp
theorem ft:strand 1 0 f2=R 1^2*G 1*G 3:=by
 rw[seq_f2,R_eq 2,R_eq 3]
 linear_combination -R 1^2*G 3*invOfG 1 Dp
def meanC:Series:=(2*R 1^3+R 1^6)*G 6+R 1^2*G 2-2*R 1*G 1
theorem cx_expr:CX=G 3*G 2^2*G 1*meanC:=by
 unfold CX M meanC
 rw[lw,R_eq 2]
 ring
theorem dx_expr:DX=G 4*G 2^2*G 1^2+G 4*G 2*G 6*G 1*G 3*(1+R 1^3+R 1^6):=by
 unfold DX M
 rw[seq_oneMod0,seq_oneMod1,seq_oneMod2,fz,fo,ft,R_eq 2,R_eq 4]
 linear_combination -G 4*G 2^2*G 1*invOfG 1 Dp
theorem cancel_mean:
  meanC*(1-R 1^4)+R 1*((1-R 1^3)*G 1+(1-R 1^2)*G 6*(1+R 1^3+R 1^6))=0:=by
 unfold meanC
 rw[oneTwo,twoSix]
 ring
theorem cancel_total:CX+DX*R 1=0:=by
 rw[cx_expr,dx_expr]
 linear_combination G 3*G 2^2*G 1*G 4*cancel_mean -
  G 3*G 2^2*G 1*meanC*invOfG 4 Dp -
  R 1*G 2^2*G 1^2*G 4*invOfG 3 Dp -
  R 1*G 3*G 2*G 1*G 4*G 6*(1+R 1^3+R 1^6)*invOfG 2 Dp
end
end
section
set_option linter.unusedSimpArgs false
open Finset Biv
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
def gC(x:Cell):ℤ:=leftWeight x.1+x.2.1-2*x.2.2.2
def gD(x:Cell):ℤ:=
 (x.2.2.2:ℤ)+1+(((2*x.2.1+x.2.2.2+3)/3:ℕ):ℤ)-((2*x.2.1+2)/3:ℕ)
def weight(x:Cell):ℤ:=hWeight x.1+yWeight x.2.1
def bias(x:Cell):ℤ:=x.2.2.2
def degMark(x:Cell):ℤ:=(x.1:ℤ)+x.2.1+2*x.2.2.1
def count(w:ℕ):ℕ:=(sheets w).card
def slope(w:ℕ):ℤ:= ∑x∈sheets w,degMark x
theorem atC(w a:ℕ):
  pick w 0 (CX*R a) =
   ∑x∈face w a 3 2 2 1,gC x:=by
 have atC0:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a leftWeight unitZ unitZ unitZ
 have atC1:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ natZ unitZ unitZ
 have atC2:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ unitZ unitZ natZ
 simp only[seq_one,seq_nat (by decide:0<1),seq_nat (by decide:0<2),
  seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one] at atC0 atC1 atC2
 unfold CX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atC0,atC1,atC2]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold gC
 ring
theorem atD(w a:ℕ):
  pick w 0 (DX*R a) =
   ∑x∈face w a 4 2 2 1,gD x:=by
 have atD0:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ unitZ unitZ natZ
 have atD1:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ unitZ unitZ unitZ
 have atD2:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ (oneMod 0) unitZ f0
 have atD3:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ (oneMod 1) unitZ f1
 have atD4:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ (oneMod 2) unitZ f2
 simp only[seq_one,seq_nat (by decide:0<1),seq_nat (by decide:0<2),
  seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one] at atD0 atD1 atD2 atD3 atD4
 unfold DX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atD0,atD1,atD2,atD3,atD4]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold gD
 have h:=weights x.2.1 x.2.2.2
 linear_combination -h
theorem atA(w a:ℕ):
  pick w 0 (AX*R a) =
   ∑x∈face w a 3 2 2 1,weight x:=by
 have atA0:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a hWeight unitZ unitZ unitZ
 have atA1:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ yWeight unitZ unitZ
 simp only[seq_one,seq_nat (by decide:0<1),seq_nat (by decide:0<2),
  seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one] at atA0 atA1
 unfold AX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atA0,atA1]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold weight
 ring
theorem atB(w a:ℕ):
  pick w 0 (BX*R a) =
   ∑x∈face w a 3 2 2 1,bias x:=by
 have atB0:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a unitZ unitZ unitZ natZ
 simp only[seq_one,seq_nat (by decide:0<1),seq_nat (by decide:0<2),
  seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one] at atB0
 unfold BX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atB0]
 refine sum_congr rfl fun x _=> ?_
 unfold bias
 ring
theorem atY(w a:ℕ):
  pick w 0 (YX*R a) =
   ∑x∈face w a 1 2 3 1,degMark x:=by
 have atY0:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a natZ unitZ unitZ unitZ
 have atY1:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a unitZ natZ unitZ unitZ
 have atY2:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a unitZ unitZ natZ unitZ
 simp only[seq_one,seq_nat (by decide:0<1),seq_nat (by decide:0<2),
  seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one] at atY0 atY1 atY2
 unfold YX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atY0,atY1,atY2]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold degMark
 ring
theorem atN(w a:ℕ):
  pick w 0 (NX*R a) =
   ∑x∈face w a 1 2 3 1,(1:ℤ):=by
 have atN0:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a unitZ unitZ unitZ unitZ
 simp only[seq_one,seq_nat (by decide:0<1),seq_nat (by decide:0<2),
  seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one] at atN0
 unfold NX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atN0]
end
section
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
def liftT(a b:ℕ):Cell→ Cell
 | (r,y,z,t)=>(r,y,z,t+(a+b*r))
def dropT(a b:ℕ):Cell→ Cell
 | (r,y,z,t)=>(r,y,z,t-(a+b*r))
def rest(w a b:ℕ):=(cells w).filter fun x=>a+b*x.1≤x.2.2.2
theorem mapT(w a b:ℕ)(f:Cell→ℤ):
  ∑x∈face w a (3+b) 2 2 1,f x =
   ∑x∈rest w a b,f (dropT a b x):=by
 have he (r y z t:ℕ):
   (r,y,z,t)∈face w a (3+b) 2 2 1↔a+(3+b)*r+2*y+2*z+t=w:=by
  rw[mem_face (by omega) Dp Dp Dp]
  simp only[high,one_mul,Nat.add_assoc]
 refine sum_nbij' (liftT a b) (dropT a b) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨r,y,z,t⟩ h
   rw[he,Nat.add_mul] at h
   simp only[liftT,rest,mem_filter,cells_mem]
   omega
 · rintro ⟨r,y,z,t⟩ h
   simp only[rest,mem_filter,cells_mem] at h
   rw[dropT,he,Nat.add_mul]
   omega
 · rintro ⟨r,y,z,t⟩ _
   simp[dropT,liftT]
 · rintro ⟨r,y,z,t⟩ h
   simp only[rest,mem_filter,cells_mem] at h
   simp[dropT,liftT,h.2]
 · rintro ⟨r,y,z,t⟩ _
   simp[dropT,liftT]
theorem pos_iff(w:ℕ):rest w 1 0=pos w:=by
 ext x
 simp only[rest,pos,mem_filter,zero_mul,add_zero]
 exact and_congr_right fun _=>by omega
theorem count_sum(w:ℕ):
  (∑_∈cells w,(1:ℤ)) + ∑_∈pos w,(1:ℤ)=count w:=by
 have h0:R 0=1:=rune_zero
 have h:=congrArg (pick w 0) width_total
 have hx:pick w 0 NX=(count w:ℤ):=by
  have ha:=atN w 0
  rw[h0,mul_one] at ha
  rw[ha]
  simp[count,sheets]
 have hc (a:ℕ):pick w 0 (G 3*G 2*G 2*G 1*R a) =
   ∑_∈face w a 3 2 2 1,(1:ℤ):=by
  simpa only[seq_one,unitZ,one_mul,R] using
   marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1)
    w a unitZ unitZ unitZ unitZ
 have ht:=hc 0
 rw[h0,mul_one] at ht
 rw[mul_add,mul_one,map_add,ht,hc,hx] at h
 have hd:=mapT w 1 0 (fun _=>1)
 rw[pos_iff] at hd
 exact(congrArg (fun j=>(∑_∈cells w,(1:ℤ))+j) hd.symm).trans h
theorem slope_sum(w:ℕ):
  (∑x∈cells w,weight x)+(∑x∈pos w,weight x) + ∑x∈cells w,bias x =
   slope w:=by
 have h0:R 0=1:=rune_zero
 have h:=congrArg (pick w 0) moment_total
 have hy:=atY w 0
 have ha:=atA w 0
 have hb:=atB w 0
 rw[h0,mul_one] at hy ha hb
 rw[mul_add,mul_one,map_add,map_add,ha,atA,hb,hy] at h
 have hd:=mapT w 1 0 weight
 rw[pos_iff] at hd
 have hx:(fun x=>weight (dropT 1 0 x))=weight:=by
  funext x
  rcases x with ⟨r,y,z,t⟩
  rfl
 change (∑x∈face w 1 3 2 2 1,weight x)=∑x∈pos w,weight (dropT 1 0 x) at hd
 rw[hd,hx] at h
 exact h
theorem bias_shift(w:ℕ):(∑x∈pos w,bias x)=∑x∈cells w,bias x:=by
 apply sum_subset (filter_subset ..)
 intro x hx hn
 simp only[mem_filter,hx,true_and,not_lt] at hn
 unfold bias
 omega
theorem canceled(w e:ℕ):
  (∑x∈rest w (e+1) 0,gC (dropT (e+1) 0 x)) +
   ∑x∈rest w (e+2) 1,gD (dropT (e+2) 1 x)=0:=by
 rw[←mapT,←mapT,←atC,←atD,←map_add]
 have h:R (e+2)=R 1*R (e+1):=by
  rw[←R_add];congr 1;omega
 rw[h,←mul_assoc,←add_mul,cancel_total,zero_mul,map_zero]
end
end Aster71.Trim
end
end
section
set_option autoImplicit false
namespace Aster71.Trim
section
set_option linter.unusedSectionVars false
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
def firstVal(m a d:ℕ)(p:Cell):ℤ:=
 let j:=p.2.2.2
 ((m+1-j-(j+2)/3-(m+(p.1+p.2.1+d)-j-a):ℕ):ℤ)
theorem firstVal_eq(ha:2*w≤a)(hm:4*w≤3*m)
  (hn:b+c+d≤w)(hj:j≤w):
  firstVal m a d (b,c,s,j) =
   (m:ℤ)+1-j-((j+2)/3:ℕ)-((m+b+c+d-j-a:ℕ):ℤ):=by
 unfold firstVal
 dsimp only
 omega
theorem firstVal_at(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e z+3*d=w)(h:(b,c,s,j)∈hit (W e z) e):
  firstVal m a d (b,c,s,j) =
   (m:ℤ)+1-j-((j+2)/3:ℕ)-((m+b+c+d-j-a:ℕ):ℤ):=by
 rw[hit_mem] at h
 unfold raw at h
 exact firstVal_eq ha hm (by omega) (by omega)
def origin(m e:ℕ):ℤ:=(m:ℤ)-1-2*e
def tailA(x e:ℕ)(p:Cell):ℤ:=
 ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1):ℕ):ℤ)
def tailB(x e:ℕ)(p:Cell):ℤ:=
 ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1)-2*p.2.2.2:ℕ):ℤ)
def arg(w m a k:ℕ):=w+m-a-2*k-4
def subC(e:ℕ)(p:Cell):ℤ:=
 if e+1+0*p.1≤p.2.2.2 then gC (dropT (e+1) 0 p) else 0
def subD(e:ℕ)(p:Cell):ℤ:=
 if e+2+1*p.1≤p.2.2.2 then gD (dropT (e+2) 1 p) else 0
theorem incomeA(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e n+3*d=w)(hp:(r,y,z,u)∈cells n):
  firstVal m a d (left e (r,y,z,u))+countA e (r,y,z,u) =
   origin m e-weight (r,y,z,u)+bias (r,y,z,u) -
    tailA (arg w m a (d+e)) e (r,y,z,u):=by
 have hh:=firstVal_at ha hm hw (mem_filter.mp (valid_left hp e)).1
 rw[cells_mem] at hp
 rw[left,hh]
 simp only[origin,weight,bias,countA,size,hWeight,yWeight,tailA,arg]
 have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
 have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
 have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
 have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by omega
 have h₀:(3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3:=by simpa using hj 0
 unfold W at hw
 omega
theorem incomeB'(e m r y u:ℕ):
  (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
   ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ) + ↑(countB e (r,y,z,u)) =
   origin m e-weight (r,y,z,u)-2*bias (r,y,z,u)-subC e (r,y,z,u)-subD e (r,y,z,u):=by
 simp only[origin,weight,bias,countB,size,hWeight,yWeight,subC,subD,dropT,gC,gD,leftWeight,
  Nat.zero_mul,one_mul,add_zero]
 have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
 have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
 have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
 have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by omega
 rw[hj]
 split_ifs<;>omega
theorem incomeB(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e n+3*d=w)(hp:(r,y,z,u)∈pos n):
  firstVal m a d (right e (r,y,z,u))+countB e (r,y,z,u) =
   origin m e-weight (r,y,z,u)-2*bias (r,y,z,u)-subC e (r,y,z,u)-subD e (r,y,z,u) -
    tailB (arg w m a (d+e)) e (r,y,z,u):=by
 have hh:=firstVal_at ha hm hw (mem_filter.mp (valid_right hp e)).1
 simp only[pos,mem_filter,cells_mem] at hp
 rw[right,hh,sub_add_eq_add_sub,incomeB']
 unfold W at hw
 simp only[tailB,arg]
 omega
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
theorem rem_sum(n e:ℕ):
  (∑x∈pos n,subC e x)+(∑x∈pos n,subD e x)=0:=by
 have he (a b:ℕ) (ha:0<a):
   rest n a b=(pos n).filter fun x=>a+b*x.1≤x.2.2.2:=by
  ext x
  simp only[rest,pos,mem_filter]
  constructor
  · rintro ⟨h,g⟩
    exact⟨⟨h,by omega⟩,g⟩
  · exact fun h=>⟨h.1.1,h.2⟩
 have h:=canceled n e
 rw[he _ _ (by omega),he _ _ (by omega),sum_filter,sum_filter] at h
 exact h
def tails(n e v:ℕ):=
 (∑x∈cells n,tailA v e x) + ∑x∈pos n,tailB v e x
theorem incomes(ha:2*w≤a)(hm:4*w≤3*m)(hw:W e n+3*d=w):
  (∑x∈hit (W e n) e,firstVal m a d x) +
   ↑(∑x∈lines (W e n),extra (cut x.1 x.2.1 x.2.2 e) e (W e n)) =
    origin m e*count n-slope n-tails n e (arg w m a (d+e)):=by
 rw[extra_split,W,split_hit,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_add_add_comm,
  ←sum_add_distrib,←sum_add_distrib]
 have h₁ (p:Cell) (hp:p∈cells n):
   firstVal m a d (left e p)+countA e p =
    origin m e-weight p+bias p-tailA (arg w m a (d+e)) e p:=by
  rcases p with ⟨r,y,z,u⟩
  exact incomeA ha hm hw hp
 have h₂ (p:Cell) (hp:p∈pos n):
   firstVal m a d (right e p)+countB e p =
    origin m e-weight p-2*bias p-subC e p-subD e p -
     tailB (arg w m a (d+e)) e p:=by
  rcases p with ⟨r,y,z,u⟩
  exact incomeB ha hm hw hp
 rw[sum_congr rfl h₁,sum_congr rfl h₂,←count_sum,←slope_sum,tails,mul_add]
 simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,bias_shift]
 simp only[sum_const,nsmul_eq_mul,mul_one]
 linear_combination -rem_sum n e
def ink(A:Line)(e m a d j:ℕ):=first (cut A.1 A.2.1 A.2.2 e)
 (raw A.1 A.2.1 A.2.2) m a (A.1+A.2.1+d) j
theorem hit_sum(w m a d e:ℕ):
  ((∑p∈lines w, ∑j∈range (w+1),ink p e m a d j:ℕ):ℤ) =
   ∑p∈hit w e,firstVal m a d p:=by
 let S:=((lines w) ×ˢ (range (w+1))).filter fun x=>
  cut x.1.1 x.1.2.1 x.1.2.2 e<x.2∧x.2≤raw x.1.1 x.1.2.1 x.1.2.2
 have h:(∑p∈hit w e,firstVal m a d p) =
   ∑x∈S,firstVal m a d (x.1.1,x.1.2.1,x.1.2.2,x.2):=by
  refine sum_nbij' (fun x=>((x.1,x.2.1,x.2.2.1),x.2.2.2))
   (fun x=>(x.1.1,x.1.2.1,x.1.2.2,x.2)) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  · rintro ⟨b,c,s,j⟩ h
    rw[hit_mem] at h
    simp only[S,mem_filter,mem_product,lines_mem,mem_range]
    exact⟨⟨h.1,by have hx:=h.2.2;unfold raw at hx;omega⟩,h.2⟩
  · rintro ⟨⟨b,c,s⟩,j⟩ h
    simp only[S,mem_filter,mem_product,lines_mem,mem_range] at h
    exact hit_mem.mpr ⟨h.1.1,h.2⟩
 rw[h]
 simp only[S,sum_filter,sum_product,Nat.cast_sum,ink,first,firstVal]
 refine sum_congr rfl fun p _=>sum_congr rfl fun j _=> ?_
 split<;>simp
end
section
open Finset Biv Contact
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
/-! Move between the row count in Contact and the cells of a single face. -/
theorem lines_eq(w:ℕ)(f:ℕ→ℕ→ℕ):
  ∑p∈lines w,f p.1 p.2.1 =
  ∑c∈range (w/2+1), ∑b∈range (w-2*c+1),f b c:=by
 rw[sum_sigma']
 refine sum_nbij' (fun x=>⟨x.2.1,x.1⟩)
  (fun x=>(x.2,x.1,w-2*x.1-x.2)) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨b,c,s⟩ h
   rw[lines_mem] at h
   simp only[mem_sigma,mem_range]
   omega
 · rintro ⟨c,b⟩ h
   simp only[mem_sigma,mem_range] at h
   simp only[lines_mem];omega
 · rintro ⟨b,c,s⟩ h
   rw[lines_mem] at h
   simp only[Prod.mk.injEq,true_and];omega
 · rintro ⟨c,b⟩ _
   rfl
def layerCost(a w k m d:ℕ):=
 ∑p∈lines (w-3*d), ∑i∈range (a+1-(p.1+p.2.1+d)),Tickets.fee w k m i p.1 p.2.1 d
theorem sum_layers(hk:k≤w/3)(a m:ℕ):
  cost a w k m= ∑d∈range (k+1),layerCost a w k m d:=by
 let f:=fun b c d=> ∑i∈range (a+1-(b+c+d)),Tickets.fee w k m i b c d
 have hf:Contact.rows w k f=cost a w k m:=Contact.rows_eq fun _ _ _ _ _=>rfl
 rw[←hf]
 simp only[Contact.rows,loop_eq,←sum_filter]
 have hh:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext x
  rw[mem_filter,mem_range,mem_range];omega
 rw[hh]
 refine sum_congr rfl fun d _=> ?_
 exact(lines_eq (w-3*d) (fun b c=>f b c d)).symm
theorem full_layers(a w m:ℕ):
  cost a w w m= ∑d∈range (w/3+1),layerCost a w w m d:=by
 let f:=fun b c d=> ∑i∈range (a+1-(b+c+d)),Tickets.fee w w m i b c d
 have hf:Contact.rows w w f=cost a w w m:=Contact.rows_eq fun _ _ _ _ _=>rfl
 rw[←hf]
 simp only[Contact.rows,loop_eq]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[ite_eq_left (by omega)]
 exact(lines_eq (w-3*d) (fun b c=>f b c d)).symm
theorem layer_step(ha:2*w≤a)(hm:4*w≤3*m)(ht:3*w≤2*m+k)
  (hw:3*k+n+3=w)(hd:d≤k):
  (layerCost a w k m d:ℤ)=layerCost a w w m d +
   (origin m (k-d)*count n-slope n-tails n (k-d) (arg w m a k)):=by
 have he:W (k-d) n=w-3*d:=by unfold W;omega
 have hp:layerCost a w k m d=layerCost a w w m d +
   (∑p∈lines (W (k-d) n),∑j∈range (w+1),ink p (k-d) m a d j) +
   (∑p∈lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w):=by
  unfold layerCost
  rw[he,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw[lines_mem] at h
  exact row (by omega:b+2*c+3*d+s=w) ha hm ht hd
 rw[hp,Nat.cast_add,Nat.cast_add,add_assoc]
 have h:=incomes ha hm (show W (k-d) n+3*d=w by omega)
 rw[Nat.add_sub_of_le hd] at h
 rw[←h,←hit_sum]
 have hg:W (k-d) n≤w:=by omega
 have eqi (p:Line) (hx:p∈lines (W (k-d) n)):
   (∑j∈range (w+1),ink p (k-d) m a d j) =
   ∑j∈range (W (k-d) n+1),ink p (k-d) m a d j:=by
  rcases p with ⟨b,c,s⟩
  rw[lines_mem] at hx
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw[mem_range] at hj
  simp only[ink,first,raw]
  exact ite_eq_right (by omega)
 have eqx (p:Line) (hx:p∈lines (W (k-d) n)):
   extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
   extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n):=by
  rcases p with ⟨b,c,s⟩
  rw[lines_mem] at hx
  have hu:cut b c s (k-d)≤W (k-d) n:=by unfold cut Tickets.limit;omega
  simp only[extra]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
  · intro i hi
    have hi':=(mem_sdiff.mp hi).2
    rw[mem_range] at hi'
    refine sum_eq_zero fun j _=> ?_
    split<;>omega
  · intro i _
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw[mem_range] at hj
    split<;>omega
 rw[sum_congr rfl eqi,sum_congr rfl eqx]
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
theorem rest_layer(hw:3*k+n+3=w)(ha:k<a)(hd:d≤n/3)(m:ℕ):
  layerCost a w w m (k+1+d)=layerCost (a-k-1) n n m d:=by
 unfold layerCost
 rw[show w-3*(k+1+d)=n-3*d by omega]
 refine sum_congr rfl ?_
 rintro ⟨b,c,s⟩ h
 rw[lines_mem] at h
 dsimp only
 rw[show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by omega]
 refine sum_congr rfl fun i _=> ?_
 rw[Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
  Tickets.unbounded (show b+2*c+3*d≤n by omega)]
 unfold Koala73.Pivot7101.gap
 rw[show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by omega]
theorem full_split(hw:3*k+n+3=w)(ha:k<a)(m:ℕ):
  cost a w w m=(∑d∈range (k+1),layerCost a w w m d)+cost (a-k-1) n n m:=by
 rw[full_layers,full_layers,show w/3+1=(k+1)+(n/3+1) by omega,sum_range_add]
 exact congrArg (_ + ·) (sum_congr rfl fun d h=>rest_layer hw ha
  (Nat.le_of_lt_succ (mem_range.mp h)) m)
def triangle(n:ℕ):Finset Line:=
 let a:=range (n+1)
 (a ×ˢ a ×ˢ a).filter fun p=>3*p.1+2*p.2.1+2*p.2.2≤n
theorem triangle_mem:(r,y,z)∈triangle n↔3*r+2*y+2*z≤n:=by
 simp only[triangle,mem_filter,mem_product,mem_range]
 omega
theorem cells_eq(w:ℕ)(f:Cell→ℤ):
  ∑p∈cells w,f p =
  ∑p∈triangle w,f (p.1,p.2.1,p.2.2,w-(3*p.1+2*p.2.1+2*p.2.2)):=by
 refine sum_nbij' (fun x=>(x.1,x.2.1,x.2.2.1))
  (fun x=>(x.1,x.2.1,x.2.2,w-(3*x.1+2*x.2.1+2*x.2.2))) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨r,y,z,u⟩ h
   rw[cells_mem] at h
   simp only[triangle_mem];omega
 · rintro ⟨r,y,z⟩ h
   rw[triangle_mem] at h
   simp only[cells_mem];omega
 · rintro ⟨r,y,z,u⟩ h
   rw[cells_mem] at h
   simp only[Prod.mk.injEq,true_and];omega
 · rintro ⟨r,y,z⟩ _;rfl
 · rintro ⟨r,y,z,u⟩ h
   rw[cells_mem] at h
   simp only[show w-(3*r+2*y+2*z)=u by omega]
theorem tails_eq(n k x:ℕ):
  ∑e∈range (k+1),tails n e x=(correction n k x:ℤ):=by
 rw[correction,Nat.cast_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[tails,pos,sum_filter,←sum_add_distrib,cells_eq]
 simp only[triangle,sum_filter,sum_product,Nat.cast_sum]
 refine sum_congr rfl fun r _=>sum_congr rfl fun y _=>sum_congr rfl fun z _=> ?_
 simp only[tailA,tailB]
 split_ifs<;>omega
theorem origin_sum(m k:ℕ):
  (∑e∈range (k+1),origin m e)=(k+1:ℤ)*((m:ℤ)-(k+1)):=by
 induction k with
 | zero=>simp[origin]
 | succ k ih=>
  rw[sum_range_succ,ih,origin]
  push_cast
  ring
theorem gains(m k n x:ℕ):
  (∑d∈range (k+1),(origin m (k-d)*count n-slope n-tails n (k-d) x)) =
  (k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)-correction n k x:=by
 have hh:=sum_range_reflect (fun e=>origin m e*count n-slope n-tails n e x) (k+1)
 simp only[Nat.add_sub_cancel] at hh
 rw[hh,sum_sub_distrib,sum_sub_distrib,←sum_mul,origin_sum,sum_const,nsmul_eq_mul,
   card_range,tails_eq]
 push_cast
 ring
noncomputable def middle(a w k m n:ℕ):ℤ:=
 (cost a w w m:ℤ)-cost (a-k-1) n n m+(k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)
theorem cost_formula(ha:2*w≤a)(hm:4*w≤3*m)(ht:3*w≤2*m+k)
  (hw:3*k+n+3=w):
  (cost a w k m:ℤ)=middle a w k m n-correction n k (arg w m a k):=by
 rw[sum_layers (by omega:k≤w/3),Nat.cast_sum]
 have hh (d:ℕ) (hd:d∈range (k+1)):=layer_step ha hm ht hw
  (Nat.le_of_lt_succ (mem_range.mp hd))
 rw[sum_congr rfl hh,sum_add_distrib,gains,middle,full_split hw (by omega:k<a),
  Nat.cast_add,Nat.cast_sum]
 ring
end
end
end
end Aster71.Trim
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace Aster71.Trim
section
set_option linter.unusedSectionVars false
open Finset Biv Contact
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
theorem count_eq(w:ℕ):count w=momentN 0 w:=by
 rw[←moment_eq (by decide)]
 simp[count]
theorem total_deg(w:ℕ):
  (∑x∈sheets w,(prefixDegree x:ℤ))=momentN 1 w:=by
 rw[←moment_eq (by decide)]
 simp only[pow_one,Nat.cast_sum]
theorem slope_eq(w:ℕ):
  slope w=(w:ℤ)*count w-momentN 1 w:=by
 have hh:(∑x∈sheets w,(x.1:ℤ))= ∑x∈sheets w,(x.2.2.2:ℤ):=by
  let sw:Cell→ Cell:=fun (b,c,d,s)=>(s,c,d,b)
  have h:∀x∈sheets w,sw x∈sheets w:=by
   rintro ⟨b,c,d,s⟩ hx
   rw[sheet_mem] at hx
   rw[show sw (b,c,d,s)=(s,c,d,b) by rfl,sheet_mem]
   omega
  refine sum_nbij' sw sw h h ?_ ?_ ?_<;>rintro ⟨b,c,d,s⟩ _<;>rfl
 have hm:(w:ℤ)*count w= ∑_∈sheets w,(w:ℤ):=by
  rw[sum_const,nsmul_eq_mul,mul_comm];rfl
 rw[eq_sub_iff_add_eq,←total_deg,hm,slope]
 have hz:=sub_eq_zero.mpr hh
 rw[←sum_sub_distrib] at hz
 conv_rhs=>rw[←add_zero (∑_∈sheets w,(w:ℤ)),←hz]
 rw[←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl ?_
 rintro ⟨b,c,d,s⟩ hx
 rw[sheet_mem] at hx
 simp only[degMark,prefixDegree]
 omega
theorem r_eq(w:ℕ):
  (∑x∈cells w,(x.1:ℤ)) + ∑x∈pos w,(x.1:ℤ) =
   slope w-momentN 1 w:=by
 have hm:M 3*G 2*G 2*G 1*(1+R 1)=G 1*G 2*M 3*G 1:=by
  rw[oneTwo];ring
 have h0:R 0=1:=rune_zero
 have hc (a:ℕ):pick w 0 (M 3*G 2*G 2*G 1*R a) =
   ∑x∈face w a 3 2 2 1,(x.1:ℤ):=by
  simpa only[seq_one,seq_nat (by decide:0<3),natZ,unitZ,mul_one,R] using
   marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1)
    w a natZ unitZ unitZ unitZ
 have hd:pick w 0 (G 1*G 2*M 3*G 1*R 0)= ∑x∈sheets w,(x.2.2.1:ℤ):=by
  simpa only[seq_one,seq_nat (by decide:0<3),natZ,unitZ,one_mul,mul_one,R,sheets] using
   marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1)
    w 0 unitZ unitZ natZ unitZ
 have h:=congrArg (pick w 0) hm
 have ht:=hc 0
 rw[h0,mul_one] at ht hd
 rw[mul_add,mul_one,map_add,ht,hc,hd] at h
 have hx:=mapT w 1 0 (fun x=>(x.1:ℤ))
 rw[pos_iff] at hx
 rw[hx] at h
 refine h.trans ?_
 rw[slope,←total_deg,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 simp only[prefixDegree,degMark]
 omega
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Biv Contact
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
section
def skew(x:Cell):ℤ:=(x.2.2.1:ℤ)-x.2.1
def flipYZ:Cell→ Cell:=fun (r,y,z,u)=>(r,z,y,u)
theorem skew_sum{S:Finset Cell}(h:∀x∈S,flipYZ x∈S):
  ∑x∈S,skew x=0:=by
 have hh:(∑x∈S,(x.2.2.1:ℤ))= ∑x∈S,(x.2.1:ℤ):=by
  refine sum_nbij' flipYZ flipYZ h h ?_ ?_ ?_<;>rintro ⟨r,y,z,u⟩ _<;>rfl
 unfold skew
 rw[sum_sub_distrib,hh,sub_self]
theorem flip_cell(n:ℕ):∀x∈cells n,flipYZ x∈cells n:=by
 rintro ⟨r,y,z,u⟩ hx
 rw[cells_mem] at hx
 rw[flipYZ,cells_mem]
 omega
theorem flip_pos(n:ℕ):∀x∈pos n,flipYZ x∈pos n:=by
 rintro ⟨r,y,z,u⟩ hx
 rw[pos,mem_filter] at hx ⊢
 exact⟨flip_cell n _ hx.1,hx.2⟩
theorem tails_high(hh:2*e+2*n≤x):
  tails n e x=((x:ℤ)-2*e-n)*count n-(slope n-momentN 1 n):=by
 let L:=(x:ℤ)-2*e-n
 have ha:(∑p∈cells n,tailA x e p) =
   L*(∑_∈cells n,(1:ℤ)) - ∑p∈cells n,(p.1:ℤ) +
   (∑p∈cells n,skew p) + ∑p∈cells n,bias p:=by
  rw[mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨r,y,z,u⟩ hp
  rw[cells_mem] at hp
  simp only[mul_one,L,tailA,skew,bias]
  omega
 have hb:(∑p∈pos n,tailB x e p) =
   L*(∑_∈pos n,(1:ℤ)) - ∑p∈pos n,(p.1:ℤ) +
   (∑p∈pos n,skew p) - ∑p∈pos n,bias p:=by
  rw[mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl ?_
  rintro ⟨r,y,z,u⟩ hp
  rw[pos,mem_filter,cells_mem] at hp
  simp only[mul_one,L,tailB,skew,bias]
  omega
 rw[tails,ha,hb,bias_shift,skew_sum (flip_cell _),skew_sum (flip_pos _),←r_eq,←count_sum]
 unfold L
 ring
theorem correction_high(hh:2*k+2*n≤x):
  (correction n k x:ℤ) =
   (k+1:ℤ)*(((x:ℤ)-k-n)*count n-(slope n-momentN 1 n)):=by
 rw[←tails_eq]
 have he (e:ℕ) (he:e∈range (k+1)):
   tails n e x= origin (x+1) e*count n-((n:ℤ)*count n+slope n-momentN 1 n):=by
  rw[tails_high (by rw[mem_range] at he;omega),origin]
  push_cast
  ring
 rw[sum_congr rfl he,sum_sub_distrib,←sum_mul,origin_sum,sum_const,card_range,nsmul_eq_mul]
 push_cast
 ring
end
section
noncomputable def add3(k:ℕ)(p:Shape):Shape:=p+Finsupp.single 3 k
noncomputable def sub3(k:ℕ)(p:Shape):Shape:=p-Finsupp.single 3 k
theorem slot3(p:Shape)(k:ℕ):add3 k p 3=p 3+k:=by
 simp[add3]
theorem add3_degree(p:Shape)(k:ℕ):(add3 k p).degree=p.degree+k:=by
 simp[add3,Finsupp.degree_single]
theorem add3_order(p:Shape)(k:ℕ):ord (add3 k p)= ord p+3*k:=by
 rw[ord_eq,ord_eq,slot3]
 simp only[add3,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega
theorem nCy5(p:Shape)(k:ℕ):sub3 k (add3 k p)=p:=by
 exact add_tsub_cancel_right _ _
theorem nc0z(p:Shape)(h:k≤p 3):add3 k (sub3 k p)=p:=by
 apply tsub_add_cancel_of_le
 intro j
 by_cases hj:j=3
 · subst j
   simpa using h
 · simp[Ne.symm hj]
theorem entries_split(hw:3*k+n+3=w)(ha:k<a){M:Type} [AddCommMonoid M]
  (f:Shape→M):
  ∑p∈Contact.entries a w w,f p= ∑p∈Contact.entries a w k,f p +
   ∑p∈Contact.entries (a-k-1) n n,f (add3 (k+1) p):=by
 have he:(Contact.entries a w w).filter (fun p=>p 3≤k)=Contact.entries a w k:=by
  ext p
  simp only[mem_filter,entry]
  omega
 rw[←sum_filter_add_sum_filter_not (Contact.entries a w w) (fun p=>p 3≤k),he]
 congr 1
 symm
 have hd (p:Shape) (hp:p∈(Contact.entries a w w).filter fun p=> ¬ p 3≤k):
   add3 (k+1) (sub3 (k+1) p)=p:=nc0z p (by have:=(mem_filter.mp hp).2;omega)
 refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _=>nCy5 ..) hd ?_
 · intro p hp
   simp only[mem_filter,entry,slot3,add3_degree,add3_order] at hp ⊢
   omega
 · intro p hp
   have h:=hd p hp
   have ho:=add3_order (sub3 (k+1) p) (k+1)
   have he:=add3_degree (sub3 (k+1) p) (k+1)
   rw[h] at ho he
   rw[entry]
   rw[mem_filter,entry] at hp
   have hv:=ord_eq (sub3 (k+1) p)
   omega
 · intro p _
   rfl
end
section
theorem size_int(ha:w≤a):
  (sizeBox a w:ℤ)=((a:ℤ)+1)*count w-momentN 1 w:=by
 have hh:sizeBox a w+momentN 1 w=(a+1)*count w:=by
  rw[size_sheet,←moment_eq (by decide)]
  have he:(a+1)*count w= ∑_∈sheets w,(a+1):=by
   rw[sum_const,smul_eq_mul,mul_comm];rfl
  rw[he,←sum_add_distrib]
  refine sum_congr rfl fun p hp=> ?_
  have:=(prefix_le hp).trans ha
  rw[pow_one]
  omega
 rw[eq_sub_iff_add_eq]
 exact_mod_cast hh
theorem cost_high(ha:2*w≤a)(hw:3*k+n+3=w)(hm:m=a+2*w):
  (cost a w k m:ℤ)=(cost a w w m:ℤ)-cost (a-k-1) n n m +
   (k+1:ℤ)*sizeBox (a-k-1) n:=by
 have he:(arg w m a k:ℤ)-k-n=(m:ℤ)-a-1:=by
  unfold arg;omega
 rw[cost_formula ha (by omega) (by omega) hw,middle,
  correction_high (by unfold arg;omega),he,size_int (by omega:n≤a-k-1)]
 rw[show((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
 ring
theorem columns_high(ha:2*w≤a)(hw:3*k+n+3=w)(hd:d*a≤m):
  (columns a w k d m:ℤ)=(columns a w w d m:ℤ)-columns (a-k-1) n n d m +
   d*(k+1:ℤ)*sizeBox (a-k-1) n:=by
 have ht:columns a w w d m+d*(k+1)*sizeBox (a-k-1) n =
   columns a w k d m+columns (a-k-1) n n d m:=by
  have hs:d*(k+1)*sizeBox (a-k-1) n =
    ∑_∈Contact.entries (a-k-1) n n,d*(k+1):=by
   rw[sum_const,smul_eq_mul,mul_comm];rfl
  unfold columns
  rw[entries_split hw (by omega),hs,add_assoc,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p hp=> ?_
  have hb:=(entry.mp hp).1
  have hc:=(Nat.mul_le_mul_left d (show p.degree+(k+1)≤a by omega)).trans hd
  rw[add3_degree,Nat.mul_add]
  rw[Nat.mul_add] at hc
  omega
 have ht':=congrArg (Nat.cast:ℕ→ℤ) ht
 push_cast at ht'
 omega
theorem balance(ha:2*w≤a)(hw:3*k+n+3=w)(hm:m=a+2*w)
  (hf:costFast a w m=m*massFast a w-1*degFast a w)
  (ht:costFast (a-k-1) n m=m*massFast (a-k-1) n-1*degFast (a-k-1) n):
  cost a w k m≤columns a w k 1 m:=by
 apply Int.ofNat_le.mp
 rw[cost_high ha hw hm,columns_high ha hw (by omega),
  cost_fast (by omega:w≤a),cost_fast (by omega:n≤a-k-1),hf,ht,
  linear_fast (by omega:w≤a) (by omega),linear_fast (by omega:n≤a-k-1) (by omega)]
 simp only[Nat.cast_one,one_mul]
 exact le_rfl
end
section
def price(a w k m:ℕ):ℤ:=
 let K:=k+1
 let n:=w-3*K
 (costFast a w m:ℤ)-costFast (a-K) n m +
  K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))
noncomputable def errorFix(a w k m:ℕ):=correction (w-3*(k+1)) k (arg w m a k)
theorem price_eq(ha:2*w≤a)(hw:3*(k+1)≤w)(hm:4*w≤3*m)(ht:3*w≤2*m+k):
  (cost a w k m:ℤ)=price a w k m-errorFix a w k m:=by
 rw[cost_formula ha hm ht (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
  cost_fast (by omega:w≤a),cost_fast (by omega:w-3*(k+1)≤a-k-1),slope_eq,count_eq]
 simp only[Nat.sub_sub,Nat.cast_add,Nat.cast_one]
def charge(a w k m:ℕ):=error (arg w m a k)
theorem bracket(ha:2*w≤a)(hw:3*(k+1)≤w)(hm:4*w≤3*m)(ht:3*w≤2*m+k):
  price a w k m-charge a w k m≤(cost a w k m:ℤ) ∧
  (cost a w k m:ℤ)≤price a w k m:=by
 rw[price_eq ha hw hm ht,charge,errorFix]
 have:=correction_le (w-3*(k+1)) k (arg w m a k)
 omega
def pass(a w k m:ℕ):Bool:=decide (2*w≤a∧3*(k+1)≤w∧4*w≤3*m∧3*w≤2*m+k)
def testFee(a w k b m e δ j:ℕ):Bool:=
 let v:=m-e*j
 let z:=m-(e+1)*j
 pass a w k v && pass (a-b) (w-6) (k-2) z &&
  decide (price a w k v+charge (a-b) (w-6) (k-2) z ≤
   (δ:ℤ)+price (a-b) (w-6) (k-2) z)
theorem checked_price(h:pass a w k m=true):
  price a w k m-charge a w k m≤(cost a w k m:ℤ) ∧
  (cost a w k m:ℤ)≤price a w k m:=by
 rw[pass,decide_eq_true_eq] at h
 exact bracket h.1 h.2.1 h.2.2.1 h.2.2.2
theorem checked_fee{δ:ℕ}(h:testFee a w k b m e δ j=true):
  cost a w k (m-e*j)≤δ+cost (a-b) (w-6) (k-2) (m-(e+1)*j):=by
 simp only[testFee,Bool.and_eq_true,decide_eq_true_eq] at h
 have:=(checked_price h.1.1).2
 have:=(checked_price h.1.2).1
 omega
end
end
end Aster71.Trim
end
section
/-! Compare two correction terms before taking an upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Aster71.Trim
open Finset Biv Contact
variable{n k x y r R K a b w v z j d:ℕ}
def pulse(x:ℕ):=if x=0 then 0 else 1
theorem series_pulse(n k x:ℕ):
  576*series 2 k (series 4 n (series 3 n (series 1 n pulse))) x≤(x+10)^4:=by
 have h₀:pulse 0=0:=rfl
 have h₁ (x:ℕ):1*series 1 n pulse x≤(x+1)^1:=by
  simpa using series_est (p:=1) (n:=0) (s:=0) (c:=1) (f:=pulse) h₀
   (fun i=>by simp[pulse];split<;>decide) (fun t=>by simp) n x
 have h₂ (x:ℕ):6*series 3 n (series 1 n pulse) x≤(x+4)^2:=by
  simpa only[Nat.add_assoc] using series_est (p:=3) (series_zero h₀ 1 n) h₁
   (fun t=>by ring_nf;omega) n x
 have h₃ (x:ℕ):72*series 4 n (series 3 n (series 1 n pulse)) x≤(x+8)^3:=by
  simpa only[Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero h₀ 1 n) 3 n) h₂
   (fun t=>by ring_nf;omega) n x
 simpa only[Nat.add_assoc] using series_est (p:=2)
  (series_zero (series_zero (series_zero h₀ 1 n) 3 n) 4 n) h₃
  (fun t=>by ring_nf;omega) k x
def cellLoss(R x e p q z:ℕ):=
 let u:=R-(3*p+2*q+2*z)
 let h:=x-(2*e+4*p+3*q+z)
 if 3*p+2*q+2*z≤R then h+(if 0<u then h-2*u else 0) else 0
theorem one_cell(hr:r≤R)(hd:y+2*(R-r)≤x+d)(e p q z:ℕ):
  cellLoss r y e p q z≤cellLoss R x e p q z +
   2*d*pulse (y-2*e-4*p-3*q-1*z):=by
 by_cases hh:y-2*e-4*p-3*q-1*z=0
 · rw[hh,show pulse 0=0 from rfl]
   simp only[cellLoss,mul_zero,add_zero]
   split_ifs<;>omega
 rw[show pulse (y-2*e-4*p-3*q-1*z)=1 by simp only[pulse,if_neg hh],mul_one]
 simp only[cellLoss]
 split_ifs<;>omega
private theorem sum_extend{f g:ℕ→ℕ}(hr:r≤R)
  (h:∀i,f i≤g i): ∑i∈range (r+1),f i≤ ∑i∈range (R+1),g i:=by
 refine(sum_le_sum (s:=range (r+1)) (fun i _=>h i)).trans ?_
 exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros;omega)
theorem compare_loss(hr:r≤R)(hk:k≤K)(hd:y+2*(R-r)≤x+d):
  correction r k y≤correction R K x+d*(y+10)^4/288:=by
 have h:correction r k y≤correction R K x +
   2*d*series 2 (K+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) pulse))) y:=by
  change (∑e∈range (k+1), ∑p∈range (r+1), ∑q∈range (r+1),
   ∑z∈range (r+1),cellLoss r y e p q z) ≤
   (∑e∈range (K+1), ∑p∈range (R+1), ∑q∈range (R+1),
   ∑z∈range (R+1),cellLoss R x e p q z)+_
  simp only[series,mul_sum,←sum_add_distrib]
  exact sum_extend hk fun e=>sum_extend hr fun p=>
   sum_extend hr fun q=>sum_extend hr fun z=>one_cell hr hd e p q z
 apply h.trans
 apply Nat.add_le_add_left
 rw[Nat.le_div_iff_mul_le (by decide)]
 apply le_trans _ (Nat.mul_le_mul_left d (series_pulse (R+1) (K+1) y))
 exact le_of_eq (by ring)
def changeFee(R r x y:ℕ):=
 if y=0 then 0 else min (error y) ((y+2*(R-r)-x)*(y+10)^4/288)
theorem change_bound(hr:r≤R)(hk:k≤K):
  correction r k y≤correction R K x+changeFee R r x y:=by
 unfold changeFee
 split
 · subst y
   simp[correction]
 have h:=compare_loss (x:=x) (y:=y) (d:=y+2*(R-r)-x) hr hk (by omega)
 have:=correction_le r k y
 omega
def testStep(a w k b u m e δ j:ℕ):Bool:=
 let v:=m-e*j
 let z:=m-(e+1)*j
 pass a w k v && pass (a-b) (w-u) (k-2) z && decide (
  w-u-3*(k-2+1)≤w-3*(k+1) ∧
  price a w k v+(changeFee (w-3*(k+1)) (w-u-3*(k-2+1))
   (arg w v a k) (arg (w-u) z (a-b) (k-2)):ℤ)≤(δ:ℤ)+price (a-b) (w-u) (k-2) z)
theorem checked_step{m e δ u:ℕ}(h:testStep a w k b u m e δ j=true):
  cost a w k (m-e*j)≤δ+cost (a-b) (w-u) (k-2) (m-(e+1)*j):=by
 simp only[testStep,pass,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩:=h
 have h₁:=price_eq ha hb hc hd
 have h₂:=price_eq hi hj hl hn
 have h₃:=change_bound (x:=arg w (m-e*j) a k)
  (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-2)) hr (Nat.sub_le k 2)
 unfold errorFix at h₁ h₂
 omega
def testStepAt(t a w k b u m e δ j:ℕ):Bool:=
 let v:=m-e*j
 let z:=m-(e+1)*j
 pass a w k v && pass (a-b) (w-u) (k-t) z && decide (
  w-u-3*(k-t+1)≤w-3*(k+1) ∧
  price a w k v+(changeFee (w-3*(k+1)) (w-u-3*(k-t+1))
   (arg w v a k) (arg (w-u) z (a-b) (k-t)):ℤ)≤(δ:ℤ)+price (a-b) (w-u) (k-t) z)
theorem checked_stepAt{m e δ u t:ℕ}(h:testStepAt t a w k b u m e δ j=true):
  cost a w k (m-e*j)≤δ+cost (a-b) (w-u) (k-t) (m-(e+1)*j):=by
 simp only[testStepAt,pass,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩:=h
 have h₁:=price_eq ha hb hc hd
 have h₂:=price_eq hi hj hl hn
 have h₃:=change_bound (x:=arg w (m-e*j) a k)
  (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-t)) hr (Nat.sub_le k t)
 unfold errorFix at h₁ h₂
 omega
end Aster71.Trim
end
section
set_option autoImplicit false
section HingeFrame
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Aster71.Hinge
variable{C R E f B J i j t b:Nat}
def Seat(C R E f J i b j:Nat):Prop:=
 let s:=R+2*f-b
 let r:=min E (J/2)
 j≤3*i∧j≤2*i+r∧j≤3*s∧j≤2*s+r ∧
 j≤ s+b+(C-f)∧j≤ s+b+r∧4*j≤6*s+3*b ∧
 3*j≤4*s+2*b+r∧j≤ i+J∧j≤ s+J∧2*j≤2*s+b+J
structure Phase(C R E f J:Nat):Prop where
 bound:R≤E
 less:E≤C
 set:f≤C
 pos:0<f
 first:f+min E (f-1)≤J
 last:J≤f+min E f
def brim(R f J t:Nat):=min (R+f-t) (2*R+2*f-J-2*t)
theorem advance(h:Phase C R E f J)(hb:b≤R+2*f)
  (hs:Seat C R E f J i b j)(hp:¬ Seat C R E f (J-1) i b j):
  f+J≤j:=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 simp only[Seat] at hs hp
 apply Classical.byContradiction
 intro h
 apply hp
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hs
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem Phase.steps(h:Phase C R E f J):
  0<J∧f≤J∧J≤2*f∧f+min E (f-1)≤J∧f=max ((J+1)/2) (J-E):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 omega
theorem Phase.lower(h:Phase C R E f J)(hb:b≤R+2*f)
  (hs:Seat C R E f J i b (f+J+t)):
  t≤R∧J+t≤C+R∧f+t≤ i∧b≤brim R f J t:=by
 have hx:=h.steps
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 simp only[Seat] at hs
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hs
 unfold brim
 exact⟨by omega,by omega,by omega,by omega⟩
theorem Phase.accept(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t≤ i)(hu:b≤brim R f J t):
  Seat C R E f J i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim at hu
 unfold Seat
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem Phase.previous(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t< i)(hu:b<brim R f J t):
  Seat C R E f (J-1) i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim at hu
 unfold Seat
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem edge(h:Phase C R E f J)(hb:b≤R+2*f):
  Seat C R E f J i b j∧ ¬ Seat C R E f (J-1) i b j↔
   ∃t,j=f+J+t∧t≤R∧J+t≤C+R∧f+t≤ i∧b≤brim R f J t ∧
    (b=brim R f J t∨i=f+t):=by
 constructor
 · rintro ⟨hs,hp⟩
   have he:=advance h hb hs hp
   obtain⟨t,rfl⟩:∃t,j=f+J+t:=⟨j-(f+J),by omega⟩
   obtain⟨ht,hz,hi,hu⟩:=h.lower hb hs
   refine⟨t,rfl,ht,hz,hi,hu,?_⟩
   apply Classical.byContradiction
   intro hn
   exact hp (h.previous ht hz (by omega) (by omega))
 · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
   refine⟨h.accept ht hz hi hu,?_⟩
   intro hp
   have hx:=h.steps
   simp only[Seat] at hp
   obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hp
   unfold brim at he
   omega
theorem Phase.width(h:Phase C R E f J)(ht:t≤R):
  brim R f J t≤R+2*f ∧
  brim R f J t+2*t+2*J=min (R+f+t+2*J) (2*R+2*f+J):=by
 have hx:=h.steps
 unfold brim
 omega
theorem Phase.count(hC:2≤C)(h:Phase C R E f J)(ht:t≤R)(hz:J+t≤C+R):
  2*(2*f+J+2*t)≤3*(2*C+R) ∧
  brim R f J t+(C-f)+(f+t)≤2*(2*C+R):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim
 omega
variable{m a d z:Nat}
def active(C R E f J b i:Nat):=
 let s:=R+2*f-b
 let r:=min E (J/2)
 min (min (min (3*i) (2*i+r))
    (min (min (min (3*s) (2*s+r)) (min (s+b+(C-f)) (s+b+r)))
     (min ((6*s+3*b)/4) ((4*s+2*b+r)/3))))
  (min (min (i+J) (s+J)) ((2*s+b+J)/2))
theorem seats:j≤active C R E f J b i↔Seat C R E f J i b j:=by
 unfold active Seat
 simp only[Nat.le_min,Nat.le_div_iff_mul_le (by decide:0<2),
  Nat.le_div_iff_mul_le (by decide:0<3),Nat.le_div_iff_mul_le (by decide:0<4)]
 rw[Nat.mul_comm j 4,Nat.mul_comm j 3,Nat.mul_comm j 2]
 simp only[and_assoc]
theorem Seat.raise(h:Seat C R E f (J-1) i b j):Seat C R E f J i b j:=by
 simp only[Seat] at h ⊢
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=h
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem Phase.either(h:Phase C R E f J):
  f=(J+1)/2∨R+f≤J:=by
 have:=h.steps
 have:=h.bound
 omega
theorem tally_linear(ht:t≤R)(hb:J≤2*f)
  (hf:f=(J+1)/2∨R+f≤J):
  let B:=brim R f J t
  (B=R+f-t∧f=(J+1)/2∧J+2*t≤2*R) ∨
  (B=2*R+2*f-J-2*t∧2*R≤J+2*t):=by
 unfold brim
 omega
theorem tally_one(f J t R m B:Nat)(h1:t≤R)(h2:J≤2*f)
  (h3:f=(J+1)/2∨R+f≤J)(h4:2*f+J+2*t≤ m)
  (h5:B=brim R f J t):
  B+(m-(f+J+t)+1)-(f+t) =
   min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)):=by
 rw[h5]
 rcases tally_linear h1 h2 h3 with h | h<;>omega
theorem tally_two(C d a f J m t B:Nat)(hf:f≤C)
  (hf':B+(C-f)+d+(f+t)≤a)(hm:2*f+J+2*t≤ m):
  B+((min (m-(f+J+t)) (a-B-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t) (B+(m-(f+J+t)+1)-(f+t)):=by
 omega
theorem cap_tally(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)(ha:2*(2*C+R+3*d)≤a)
  (hm:3*(2*C+R+3*d)≤2*m)(hC:2≤C):
  brim R f J t +
    ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t)
    (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t))):=by
 have hy:=h.count hC ht hz
 have h₁:2*f+J+2*t≤ m:=by omega
 have h₂:brim R f J t+(C-f)+d+(f+t)≤a:=by omega
 rw[tally_two C d a f J m t _ h.set h₂ h₁,
  tally_one f J t R m _ ht h.steps.2.2.1 h.either h₁ rfl]
end Aster71.Hinge
end HingeFrame
section HingeEdges
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace Aster71.Hinge
open Finset
variable{a m C R E d f B J i j t b:ℕ}
def slice(a m C R E d f J:ℕ):=
 ∑b∈range (R+2*f+1), ∑i∈range (a-b-(C-f)-d+1),(m-i-active C R E f J b i)
abbrev Point:=Σ (_:ℕ),Σ (_:ℕ),ℕ
def stepsAt(a m C R E d f J:ℕ):Finset Point:=
 (range (R+2*f+1)).sigma fun b=>(range (a-b-(C-f)-d+1)).sigma fun i=>
  Ioc (active C R E f (J-1) b i) (min (active C R E f J b i) (m-i))
theorem in_steps:
  (⟨b,i,j⟩:Point)∈stepsAt a m C R E d f J↔
  b≤R+2*f∧i≤a-b-(C-f)-d ∧
   (Seat C R E f J i b j∧ ¬ Seat C R E f (J-1) i b j)∧j≤ m-i:=by
 simp only[stepsAt,mem_sigma,mem_range,Nat.lt_succ_iff,mem_Ioc,Nat.le_min,seats,
  show active C R E f (J-1) b i<j↔ ¬ Seat C R E f (J-1) i b j from
   lt_iff_not_ge.trans (not_congr seats)]
 tauto
theorem slice_step(a m C R E d f J:ℕ):
  slice a m C R E d f (J-1) =
   slice a m C R E d f J+(stepsAt a m C R E d f J).card:=by
 simp only[slice,stepsAt,card_sigma,Nat.card_Ioc,←sum_add_distrib]
 apply sum_congr rfl
 intro b _
 apply sum_congr rfl
 intro i _
 have ht:active C R E f (J-1) b i≤active C R E f J b i:=
  seats.mpr (Seat.raise (seats.mp le_rfl))
 omega
def rowTop(a m C R d f J t:ℕ):=
 min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)
def stair(B s n:ℕ):Finset (Σ _:ℕ,ℕ):=
 (range (B+1)).sigma fun b=>Icc s (if b=B then n else s)
theorem stair_card(B s n:ℕ):(stair B s n).card=B+(n+1-s):=by
 rw[stair,card_sigma,sum_range_succ]
 simp only[Nat.card_Icc,ite_true]
 have h:(∑b∈range B,((if b=B then n else s)+1-s))=B:=by
  rw[sum_congr rfl (g:=fun _=>1) (by
   intro b hb
   rw[if_neg (mem_range.mp hb).ne];omega)]
  simp
 rw[h]
def wedge(a m C R d f J:ℕ):Finset Point:=
 ((range (R+1)).filter (fun t=>J+t≤C+R)).sigma fun t=>
  stair (brim R f J t) (f+t) (rowTop a m C R d f J t)
theorem in_wedge(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  (⟨t,b,i⟩:Point)∈wedge a m C R d f J↔
   t≤R∧J+t≤C+R∧b≤brim R f J t∧f+t≤ i ∧
   (b=brim R f J t∨i=f+t)∧i≤a-b-(C-f)-d∧i+(f+J+t)≤m:=by
 simp only[wedge,stair,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,rowTop]
 by_cases ht:t≤R
 · by_cases hz:J+t≤C+R
   · have hx:=h.count hC ht hz
     generalize brim R f J t=B at *
     split<;>omega
   · simp[hz]
 · simp[ht]
def toPoint(f J:ℕ):Point→ Point
 | ⟨t,b,i⟩=>⟨b,i,f+J+t⟩
def fromPoint(f J:ℕ):Point→ Point
 | ⟨b,i,j⟩=>⟨j-(f+J),b,i⟩
theorem steps_wedge(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  (stepsAt a m C R E d f J).card=(wedge a m C R d f J).card:=by
 symm
 refine card_nbij' (toPoint f J) (fromPoint f J) ?_ ?_ ?_ ?_
 · rintro ⟨t,b,i⟩ hx
   obtain⟨ht,hz,hb,hi,he,h₁,h₂⟩:=(in_wedge h hC ha hm).mp hx
   have hb':=hb.trans (h.width ht).1
   exact in_steps.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
 · rintro ⟨b,i,j⟩ hx
   obtain⟨hb,hi,hx,hj⟩:=in_steps.mp hx
   obtain⟨t,rfl,ht,hz,hr,hu,he⟩:=(edge h hb).mp hx
   simp only[fromPoint,Nat.add_sub_cancel_left]
   have hpos:=h.pos
   exact(in_wedge h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
 · rintro ⟨t,b,i⟩ _
   simp only[fromPoint,toPoint,Nat.add_sub_cancel_left]
 · rintro ⟨b,i,j⟩ hx
   obtain⟨hb,_,hx,_⟩:=in_steps.mp hx
   obtain⟨t,rfl,_⟩:=(edge h hb).mp hx
   simp only[fromPoint,toPoint,Nat.add_sub_cancel_left]
def payout(a m P R J t:ℕ):=
 min (a+1-P-t) (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)))
def saving(a m P C R J:ℕ):=
 ∑t∈(range (R+1)).filter (fun t=>J+t≤C+R),payout a m P R J t
theorem slice_fee(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  slice a m C R E d f (J-1) =
   slice a m C R E d f J+saving a m (C+d) C R J:=by
 rw[slice_step,steps_wedge h hC ha hm,wedge,card_sigma,saving]
 congr 1
 refine sum_congr rfl fun t ht=> ?_
 obtain⟨hr,hz⟩:=mem_filter.mp ht
 rw[stair_card]
 exact cap_tally h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC
end Aster71.Hinge
end HingeEdges
section HingeLayer
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Aster71.Hinge
open Finset
variable{a m C R E d f B J i j t b:ℕ}
def budget(E f:ℕ):=f+min E f
theorem active_eq(i b C R E f:ℕ):
  active C R E f (budget E f) b i =
   Tickets.pairedGain i b (C-f) (R+2*f-b) E f:=by
 have he:min E (budget E f/2)=min E f:=by
  unfold budget;omega
 unfold active
 dsimp only
 rw[he]
 unfold budget Tickets.pairedGain Tickets.gain Tickets.limit
 dsimp only
 simp only[Nat.add_assoc]
theorem bump(hf:f<C):
  slice a m (C-1) (R+2) E d f (budget E f) =
   slice a m C R E d (f+1) (budget E f):=by
 have e:R+2+2*f=R+2*(f+1):=by omega
 have g:C-1-f=C-(f+1):=by omega
 simp only[slice,active,e,g]
def before(a m P C R J:ℕ):=
 ∑j∈range J,saving a m P C R (j+1)
theorem bump_total(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m)
  (hf:f<C):
  slice a m (C-1) (R+2) E d f (budget E f)+before a m (C+d) C R (budget E f) =
  slice a m C R E d (f+1) (budget E (f+1))+before a m (C+d) C R (budget E (f+1)):=by
 rw[bump hf]
 have hj:∀j,budget E f≤j→j<budget E (f+1) →
   slice a m C R E d (f+1) j =
   slice a m C R E d (f+1) (j+1)+saving a m (C+d) C R (j+1):=by
  intro j hl hu
  have phase:Phase C R E (f+1) (j+1):=by
   unfold budget at hl hu
   exact⟨hr,he,by omega,by omega,by omega,by omega⟩
  have hg:=slice_fee phase hC ha hm
  rw[Nat.add_sub_cancel] at hg
  exact hg
 have hx:=hj _ le_rfl (by unfold budget;omega)
 have hp:∀j,before a m (C+d) C R (j+1) =
   before a m (C+d) C R j+saving a m (C+d) C R (j+1):=fun j=>sum_range_succ _ _
 have h₀:budget E (f+1)=budget E f+1∨budget E (f+1)=budget E f+2:=by
  unfold budget;omega
 rcases h₀ with h | h
 · rw[h,hp,hx];omega
 · have hy:=hj (budget E f+1) (by omega) (by omega)
   rw[h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega
def total(a m C R E d:ℕ):=
 ∑f∈range (C+1),slice a m C R E d f (budget E f)
theorem total_step(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  total a m C R E d+before a m (C+d) C R (budget E C) =
   total a m (C-1) (R+2) E d+slice a m C R E d 0 0:=by
 let G:=fun j=>before a m (C+d) C R (budget E j)
 let B:=fun j=>slice a m (C-1) (R+2) E d j (budget E j)
 let F:=fun j=>slice a m C R E d j (budget E j)
 have aux:∀n≤C,(∑i∈range n,F (i+1))+G n= ∑i∈range n,B i:=by
  intro n
  induction n with
  | zero=>intro _;simp[G,budget,before]
  | succ n ih=>
   intro hn
   have hi:B n+G n=F (n+1)+G (n+1):=bump_total hC hr he ha hm hn
   specialize ih (by omega)
   rw[sum_range_succ,sum_range_succ]
   omega
 have h:=aux C le_rfl
 have h0:budget E 0=0:=by simp[budget]
 unfold total
 rw[sum_range_succ',show C-1+1=C by omega,h0]
 change (∑i∈range C,F (i+1))+_+G C=(∑i∈range C,B i)+_
 omega
theorem before_formula(hr:R≤E)(he:E≤C)(a m P:ℕ):
  before a m P C R (budget E C) =
   ∑t∈range (R+1), ∑x∈range (C+R-t),payout a m P R (x+1) t:=by
 unfold before saving
 simp only[sum_filter]
 rw[sum_comm]
 refine sum_congr rfl ?_
 intro t ht
 rw[←sum_filter]
 have h:(range (budget E C)).filter (fun j=>j+1+t≤C+R)=range (C+R-t):=by
  ext j
  simp only[mem_filter,mem_range,budget]
  omega
 rw[h]
end Aster71.Hinge
end HingeLayer
section HingePulse
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{a m P C R d t v w s i j k n:ℕ}
def drop(s i:ℕ):=max ((3*i+1)/2) (2*i-s)
def pulse(s v i:ℕ):ℕ:=(v-i)-(v-drop s i)
def loss(s v:ℕ):ℕ:= ∑i∈range v,pulse s v (i+1)
theorem pulse_add(s v i:ℕ):pulse s v i+(v-drop s i)=v-i:=by
 unfold pulse drop
 omega
theorem pulse_mono(s i:ℕ)(h:w≤v):pulse s w i≤pulse s v i:=by
 unfold pulse drop
 omega
theorem extend(s v n:ℕ)(h:v≤n):
  (∑i∈range n,pulse s v (i+1))=loss s v:=by
 unfold loss
 symm
 refine sum_subset (range_mono h) ?_
 intro i _ hi
 simp only[mem_range] at hi
 unfold pulse
 omega
theorem loss_mono(s:ℕ)(h:w≤v):loss s w≤loss s v:=by
 rw[←extend s w v h,loss]
 exact sum_le_sum fun i _=>pulse_mono _ _ h
theorem loss_lip(s v w:ℕ):loss s v≤loss s w+v*(v-w):=by
 by_cases hv:v≤w
 · exact(loss_mono s hv).trans (Nat.le_add_right _ _)
 rw[←extend s w v (by omega),loss]
 have h:v*(v-w)= ∑_i∈range v,(v-w):=by simp
 rw[h,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 unfold pulse drop
 omega
def triangle(v:ℕ):= ∑i∈range v,(v-i)
theorem triangle_twice(v:ℕ):2*triangle v=v*(v+1):=by
 induction v with
 | zero=>simp[triangle]
 | succ v ih=>
  have h:triangle (v+1)=triangle v+(v+1):=by
   unfold triangle
   rw[sum_range_succ',Nat.add_comm _ (v+1-0),Nat.sub_zero,Nat.add_comm (v+1)]
   simp
  rw[h,Nat.mul_add,ih]
  ring
theorem budget_loss(s v:ℕ):loss s v≤triangle (v-1):=by
 have h:(∑i∈range v,(v-(i+1)))=triangle (v-1):=by
  cases v with
  | zero=>simp[triangle]
  | succ v=>rw[sum_range_succ];simp[triangle]
 rw[←h,loss]
 refine sum_le_sum fun i _=> ?_
 exact Nat.sub_le _ _
theorem loss_split(s v n:ℕ)(hn:v+s≤2*(n+1)):
  loss s v + ∑i∈range n,(v-drop s (i+1))=triangle (v-1):=by
 have hh:(∑i∈range n,(v-drop s (i+1))) =
   ∑i∈range v,(v-drop s (i+1)):=by
  by_cases h:n≤v
  · refine sum_subset (range_mono h) ?_
    intro i _ hi
    simp only[mem_range] at hi
    unfold drop
    omega
  symm
  refine sum_subset (range_mono (show v≤n by omega)) ?_
  intro i _ hi
  simp only[mem_range] at hi
  unfold drop
  omega
 rw[hh,loss,←sum_add_distrib]
 simp only[pulse_add]
 cases v with
 | zero=>simp[triangle]
 | succ v=>rw[sum_range_succ];simp[triangle]
def gross(m R t x:ℕ):=
 min (m+1+R-(3*(x+2*t)+1)/2) (m+1+2*R-2*(x+2*t))
theorem edge_adjust(ht:t≤R)(ha:P+t≤a)(x:ℕ):
  payout a m P R x t+(m+P+R-(a+2*t)-drop (R-t) x) =
   gross m R t x:=by
 unfold payout drop gross
 omega
theorem row_adjust(ht:t≤R)(ha:P+t≤a)
  (hn:m+P+R-(a+2*t)+(R-t)≤2*(C+R-t+1)):
  (∑i∈range (C+R-t),payout a m P R (i+1) t)
    + triangle (m+P+R-(a+2*t)-1) =
   (∑i∈range (C+R-t),gross m R t (i+1))+loss (R-t) (m+P+R-(a+2*t)):=by
 rw[←loss_split (R-t) (m+P+R-(a+2*t)) _ hn,Nat.add_comm (loss _ _),
  ←Nat.add_assoc,←sum_add_distrib]
 simp only[edge_adjust ht ha]
end Aster71.Hinge
end HingePulse
section HingeBase
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Aster71.Hinge
open Finset
variable{a m C R E d f B J i j t b n v P:ℕ}
theorem sum_triangle(m n:ℕ):
  (∑i∈range n,(m-i))+triangle (m-n)=triangle m:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.add_assoc,←Nat.sub_sub]
  have h (x:ℕ):x+triangle (x-1)=triangle x:=by
   cases x with
   | zero=>simp
   | succ x=>
    unfold triangle
    rw[Nat.succ_sub_one,sum_range_succ' (n:=x)]
    simp[Nat.add_comm]
  rw[h,ih]
theorem fixed_row(hm:2*t≤m)(ht:t≤n):
  (∑i∈range (n+1),(m-i-min i t))+triangle (m-t-(n+1)) =
   triangle (m-t)+triangle t:=by
 have h:(∑i∈range (n+1),(m-i-min i t)) =
   ∑i∈range (n+1),(m-t-i+(t-i)):=by
  exact sum_congr rfl fun i _=>by omega
 have hx:=sum_triangle t (n+1)
 rw[show t-(n+1)=0 by omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at hx
 rw[h,sum_add_distrib,hx,add_right_comm,sum_triangle]
theorem origin_active(hb:b≤R):
  active C R E 0 0 b i=min i (R-b):=by
 simp only[active,Nat.mul_zero,Nat.add_zero,Nat.zero_div,Nat.min_zero,
  Nat.sub_zero]
 omega
def head(a m P R t:ℕ):=
 ∑i∈range (a-(R-t)-P+1),(m-i-min i t)
theorem origin_total(a m C R E d:ℕ):
  slice a m C R E d 0 0= ∑t∈range (R+1),head a m (C+d) R t:=by
 simp only[slice,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
 refine sum_nbij' (fun b=>R-b) (fun t=>R-t) ?_ ?_ ?_ ?_ ?_
 · intro b _
   rw[mem_range];omega
 · intro t _
   rw[mem_range];omega
 · intro b hb
   rw[mem_range] at hb;omega
 · intro t ht
   rw[mem_range] at ht;omega
 · intro b hb
   rw[mem_range] at hb
   unfold head
   rw[show R-(R-b)=b by omega,←Nat.sub_sub]
   refine sum_congr rfl fun i _=> ?_
   rw[origin_active (by omega:b≤R)]
theorem first_row(ht:t≤R)(ha:R+P≤a)(hm:2*R≤m):
  head a m P R t+triangle (m+P+R-(a+2*t)-1)=triangle (m-t)+triangle t:=by
 have h:m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1):=by omega
 rw[h,head]
 exact fixed_row (by omega) (by omega)
def countAt(a m C R d:ℕ):=
 ∑t∈range (R+1), ∑i∈range (C+R-t),payout a m (C+d) R (i+1) t
def unsigned(m C R:ℕ):=
 ∑t∈range (R+1), ∑i∈range (C+R-t),gross m R t (i+1)
def whole(m R:ℕ):= ∑t∈range (R+1),(triangle (m-t)+triangle t)
def tailLoss(a m P R:ℕ):= ∑t∈range (R+1),loss (R-t) (m+P+R-(a+2*t))
theorem low_change(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m)
  (h₀:m+d≤a+C):
  total a m C R E d+unsigned m C R+tailLoss a m (C+d) R =
   total a m (C-1) (R+2) E d+whole m R:=by
 have h:=total_step hC hr he ha hm
 rw[before_formula hr he,origin_total] at h
 let O:=fun t=>triangle (m+(C+d)+R-(a+2*t)-1)
 have h₁:countAt a m C R d+(∑t∈range (R+1),O t) =
   unsigned m C R+tailLoss a m (C+d) R:=by
  unfold countAt unsigned tailLoss O
  rw[←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun t ht=> ?_
  rw[mem_range] at ht
  exact row_adjust (by omega) (by omega) (by omega)
 have h₂:(∑t∈range (R+1),head a m (C+d) R t)+(∑t∈range (R+1),O t) =
   whole m R:=by
  rw[←sum_add_distrib,whole]
  refine sum_congr rfl fun t ht=> ?_
  rw[mem_range] at ht
  exact first_row (by omega) (by omega) (by omega)
 unfold countAt at h₁
 rw[Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end Aster71.Hinge
end HingeBase
section HingeGross
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{C R m n k t d P:ℕ}
theorem front_pairs(h:3*(2*C+R)≤2*m)(hc:R≤C)(hk:k+t≤R):
  (∑i∈range (2*k),(gross m R t (i+1):ℤ)) =
   k*(2*(m:ℤ)+2*R-6*t-3*k):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h₁:(gross m R t (2*k+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+2+3*t):=by
   unfold gross;omega
  have h₂:(gross m R t (2*k+1+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+3+3*t):=by
   unfold gross;omega
  rw[show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,h₁,h₂,ih (by omega)]
  push_cast
  ring
theorem back_pairs(h:3*(2*C+R)≤2*m)(hc:R≤C)(ht:t≤R)(hk:k+R≤C+t):
  (∑i∈range k,(gross m R t (2*(R-t)+i+1):ℤ)) =
   k*((m:ℤ)-2*R-k):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h₁:(gross m R t (2*(R-t)+k+1):ℤ)=(m:ℤ)+1-2*R-2*(k+1:ℤ):=by
   unfold gross;omega
  rw[sum_range_succ,h₁,ih (by omega)]
  push_cast
  ring
def quad(m C R t:ℤ):ℤ:=
 (R-t)*(2*m-R-3*t)+(C-R+t)*(m-C-R-t)
theorem gross_sum(hm:3*(2*C+R)≤2*m)(hc:R≤C)(ht:t≤R):
  (∑i∈range (C+R-t),(gross m R t (i+1):ℤ))=quad m C R t:=by
 rw[show C+R-t=2*(R-t)+(C+t-R) by omega,sum_range_add,
  front_pairs hm hc (by omega),back_pairs hm hc ht (by omega)]
 rw[Nat.cast_sub ht,Nat.cast_sub (show R≤C+t by omega),Nat.cast_add,quad]
 ring
def sumPoly(m C R n:ℤ):ℤ:=
 n*(3*(m^2+m-2*(R+C)*m+2*C^2)
  + 6*(C+R)*(n-1)-(n-1)*(2*n-1))
theorem signed_sum(m C R n:ℕ):
  6*(∑i∈range n,(((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i)) =
   2*sumPoly m C R n:=by
 induction n with
 | zero=>simp[sumPoly]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold sumPoly quad
  ring
theorem signed_layer(hm:3*(2*C+R)≤2*m)(hc:R≤C):
  6*((whole m R:ℤ)-unsigned m C R)=sumPoly m C R (R+1):=by
 have he:=signed_sum m C R (R+1)
 have ht:2*((whole m R:ℤ)-unsigned m C R) =
   ∑i∈range (R+1),(((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i):=by
  unfold whole unsigned
  simp only[Nat.cast_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi=> ?_
  rw[mem_range] at hi
  have hl:i≤m:=by omega
  have hall (v:ℕ):2*(triangle v:ℤ)=(v:ℤ)*(v+1):=by
   exact_mod_cast triangle_twice v
  rw[gross_sum hm hc (by omega),Nat.cast_add,mul_sub,mul_add,hall,hall,Nat.cast_sub hl]
 rw[←ht,Nat.cast_add,Nat.cast_one] at he
 omega
def stepPoly(m P R:ℤ):ℤ:=
 (R+1)*(R+2)*(2*R^2-2*R*m+2*R+3*m^2-6*m*P+3*m+6*P^2)
def partialPoly(m P R n:ℤ):ℤ:=
 stepPoly m P R-stepPoly m (P-n) (R-n)
end Aster71.Hinge
end HingeGross
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Hinge
open Finset Contact
open scoped Classical
variable{a w k p m d c b i s f e j C R P:ℕ}
/-- Outside the removed triangle the additional cap follows from the weight. -/
theorem redundant(hs:s+b≤2*f+1)(h:Tickets.Fits i b c s e j):
  Tickets.Fits i b c s (min e f) j∧j≤ i+f+min e f ∧
  j≤ s+f+min e f∧2*j≤2*s+b+f+min e f:=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
 have hx:j≤3*f+1:=by omega
 have hy:2*j≤2*s+b+2*f:=by omega
 have hz:2*j≤2*s+b+f+e:=by
  by_cases h:b+e≤f
  · omega
  omega
 refine⟨⟨h₁,?_,h₃,?_,h₅,?_,h₇,?_⟩,?_,?_,?_⟩<;>omega
theorem saturation(hs:s+b≤2*f+1)(i c e:ℕ):
  Tickets.pairedGain i b c s e f=Tickets.gain i b c s e:=by
 obtain⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁⟩:=
  redundant hs (Tickets.gain_fits i b c s e)
 apply le_antisymm
 · refine le_trans (min_le_left _ _) ?_
   unfold Tickets.gain Tickets.limit
   gcongr<;>exact min_le_left _ _
 · simp only[Tickets.pairedGain,le_min_iff]
   refine⟨?_,⟨h₉,h₁₀⟩,Nat.le_div_iff_mul_le (by decide:0<2) |>.mpr (by omega)⟩
   generalize Tickets.gain i b c s e=y at *
   simp only[Tickets.gain,Tickets.limit,le_min_iff]
   exact⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩,
    (Nat.le_div_iff_mul_le (by decide:0<4)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by decide:0<3)).mpr (by omega)⟩
def face(a w k p m d:ℕ):=
 ∑c∈range ((w-3*d)/2+1),if c+d≤p then
  ∑b∈range (w-3*d-2*c+1), ∑i∈range (a+1-(b+c+d)),
   Tickets.Joint.fee w k p m i b c d else 0
def bill(a w k p m:ℕ):= ∑d∈range (k+1),face a w k p m d
theorem unrestricted(hd:3*d≤w)(h:w<2*(p+1)+d)(a k m:ℕ):
  face a w k p m d=Trim.layerCost a w k m d:=by
 let g:=fun b c=> ∑i∈range (a+1-(b+c+d)),Tickets.fee w k m i b c d
 unfold face Trim.layerCost
 rw[Trim.lines_eq (w-3*d) g]
 refine sum_congr rfl fun c hc=> ?_
 rw[mem_range] at hc
 rw[if_pos (show c+d≤p by omega)]
 refine sum_congr rfl fun b hb=>sum_congr rfl fun i _=> ?_
 rw[mem_range] at hb
 change Tickets.Joint.fee _ _ _ _ _ _ _ _=Tickets.fee _ _ _ _ _ _ _
 unfold Tickets.Joint.fee Tickets.Joint.saved Tickets.fee Tickets.saved
 rw[saturation (by omega:w-(b+2*c+3*d)+b≤2*(p-(c+d))+1)]
theorem last_bill(hk:3*k≤w)(a m:ℕ):
  bill a w k (w/2) m=cost a w k m:=by
 rw[bill,Trim.sum_layers (by omega:k≤w/3)]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 exact unrestricted (by omega) (by omega) _ _ _
theorem face_eq(hw:w=2*C+R+3*d)(ha:w≤a)(k m:ℕ):
  face a w k (C+d) m d=total a m C R (k-d) d:=by
 rw[face,←sum_filter]
 have hf:(range ((w-3*d)/2+1)).filter (fun c=>c+d≤C+d)=range (C+1):=by
  ext c
  rw[mem_filter,mem_range,mem_range];omega
 rw[hf,total]
 refine sum_nbij' (fun c=>C-c) (fun f=>C-f) ?_ ?_ ?_ ?_ ?_
 · intro c _;rw[mem_range];omega
 · intro f _;rw[mem_range];omega
 · intro c hc;rw[mem_range] at hc;omega
 · intro f hf';rw[mem_range] at hf';omega
 · intro c hc
   rw[mem_range] at hc
   rw[slice,show w-3*d-2*c=R+2*(C-c) by omega,show C-(C-c)=c by omega]
   refine sum_congr rfl fun b hb=> ?_
   rw[mem_range] at hb
   rw[show a+1-(b+c+d)=a-b-c-d+1 by omega]
   refine sum_congr rfl fun i _=> ?_
   rw[active_eq,show C-(C-c)=c by omega]
   unfold Tickets.Joint.fee Tickets.Joint.saved
   rw[show w-(b+2*c+3*d)=R+2*(C-c)-b by omega,
    show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]
end Aster71.Hinge
end
section
set_option autoImplicit false
section HingeStack
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Aster71.Hinge
open Finset Contact
variable{a w k p m d n R P:ℕ}
def tail(a m P R:ℕ):= ∑d∈range (R+1),tailLoss a m P (R-d)
theorem change_d(hw:w=2*P+R)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))(hr:R≤k)
  (ha:2*w≤a)(hm:3*w≤2*m)(hm':m≤a)(hd:d≤R):
  6*((face a w k P m d:ℤ)-face a w k (P-1) m d+tailLoss a m P (R-d)) =
   sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ):=by
 have h:=low_change (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h
 have hx:=signed_layer (C:=P-d) (R:=R-d) (m:=m) (by omega) (by omega)
 have hf:=face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 have hg:=face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at hf
 rw[show P-d-1+d=P-1 by omega] at hg
 rw[hf,hg,←hx]
 omega
theorem series_step(hp:R≤P)(hn:n≤R+1)(m:ℕ):
  2*(∑d∈range n,sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
  partialPoly m P R n:=by
 induction n with
 | zero=>simp[partialPoly]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih (by omega),Nat.cast_sub (show n≤P by omega),
   Nat.cast_sub (show n≤R by omega),Nat.cast_succ]
  unfold partialPoly stepPoly sumPoly
  ring
theorem series_full(hp:R≤P)(m:ℕ):
  2*(∑d∈range (R+1),sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
  stepPoly m P R:=by
 rw[series_step hp le_rfl,partialPoly,Nat.cast_add,Nat.cast_one]
 unfold stepPoly
 ring
theorem change_p(hw:w=2*P+R)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))(hr:R≤k)
  (ha:2*w≤a)(hm:3*w≤2*m)(hm':m≤a):
  12*((bill a w k P m:ℤ)-bill a w k (P-1) m+tail a m P R)=stepPoly m P R:=by
 let g:=fun d=>(face a w k P m d:ℤ)-face a w k (P-1) m d
 have hs:(∑d∈range (R+1),g d)= ∑d∈range (k+1),g d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd he
  simp only[mem_range] at hd he
  unfold g
  rw[unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
 have hu:(bill a w k P m:ℤ)-bill a w k (P-1) m= ∑d∈range (R+1),g d:=by
  rw[hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
 rw[hu,tail,Nat.cast_sum,←sum_add_distrib,←series_full (by omega:R≤P) m,show(12:ℤ)=2*6 by rfl,
  mul_assoc,mul_sum (range (R+1)) _ (6:ℤ)]
 exact congrArg ((2:ℤ)*·) (sum_congr rfl fun d hd=>change_d hw hk hr ha hm hm'
  (Nat.le_of_lt_succ (mem_range.mp hd)))
def correction(a w p m:ℕ):=
 ∑i∈range (w/2-p),tail a m (p+1+i) (w-2*(p+1+i))
def refund(w p m:ℕ):=
 ∑i∈range (w/2-p),stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)
structure Scope(a w k p m:ℕ):Prop where
 size:2*w≤a
 lo:3*w≤2*m
 hi:m≤a
 room:(3*(k+1)≤w∧k+2≤p∧2*w≤5*p+4)
 cut:2*p≤w
 depth:w≤2*p+k
theorem bill_run(h:Scope a w k p m)(hn:n≤w/2-p):
  12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
    ∑i∈range n,(tail a m (p+1+i) (w-2*(p+1+i)):ℤ)) =
   ∑i∈range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ):=by
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 induction n with
 | zero=>simp
 | succ n ih=>
  specialize ih (by omega)
  have h:=change_p (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
   (by omega:w=_) (by exact⟨by omega,by omega,by omega,by omega⟩) (by omega) ha hm hm'
  rw[show p+1+n-1=p+n by omega] at h
  rw[sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
  omega
theorem bill_closed(h:Scope a w k p m):
  12*(bill a w k p m:ℤ)=12*cost a w k m-refund w p m+12*correction a w p m:=by
 have he:=bill_run h (n:=w/2-p) le_rfl
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 rw[show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
 unfold refund correction
 rw[Nat.cast_sum]
 omega
end Aster71.Hinge
end HingeStack
section HingeFast
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{a w p n m k P R:ℕ}
def atEnd(w p:ℕ)(g:ℤ→ℤ):ℤ:=
 g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(w/2:ℕ)-2)
theorem boundary(f:ℕ→ℕ→ℤ)(g:ℤ→ℤ)(s:ℤ)
  (hf:∀P R:ℕ,w=2*P+R→s*f P R=g R-g ((R:ℤ)-2))(hp:2*p≤w):
  s*(∑i∈range (w/2-p),f (p+1+i) (w-2*(p+1+i)))=atEnd w p g:=by
 have h:∀n≤w/2-p,s*(∑i∈range n,f (p+1+i) (w-2*(p+1+i))) =
   g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   rw[sum_range_succ,mul_add,ih (by omega),hf _ _ (by omega),
    show((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
    show(w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
   omega
 specialize h (w/2-p) le_rfl
 rw[show p+(w/2-p)=w/2 by omega] at h
 exact h
def antiderivative(w m r:ℤ):ℤ:=
 (r+2)*(r+4)*(40*m^2*r+60*m^2+10*m*r^2-40*m*r*w+60*m*r-60*m*w+60*m+
  28*r^3-30*r^2*w+97*r^2+20*r*w^2-60*r*w+54*r+30*w^2)
/-- The polynomial at the lower endpoint vanishes at -2. At -1 the
remaining term is quadratic. Both cases use a single final subtraction. -/
def residualFee(w p m:ℕ):ℤ:=
 if 2*(p+1)≤w then
  let r:=w-2*(p+1)
  let a:=(r+2)*(r+4)
  let u:=w%2
  let positive:=a*(40*m*m*r+60*m*m+10*m*r*r+60*m*r+60*m+28*r*r*r+
   97*r*r+20*r*w*w+54*r+30*w*w)+u*60*m*w
  let negative:=a*(40*m*r*w+60*m*w+30*r*r*w+60*r*w) +
   u*15*(4*m*m+2*m+2*w*w+6*w+3)
  (positive:ℤ)-negative
 else 0
theorem residualFee_eq(hp:2*p≤w)(m:ℕ):
  residualFee w p m=atEnd w p (antiderivative w m):=by
 unfold residualFee atEnd
 split
 next hk=>
  dsimp only
  rw[show(w:ℤ)-2*(p:ℤ)-2= ↑(w-2*(p+1)) by omega,
   show(w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
  unfold antiderivative
  rcases (show w%2=0∨w%2=1 by omega) with h|h<;>rw[h]<;>push_cast<;>ring
 next hk=>
  rw[show p=w/2 by omega,sub_self]
def rebate(w p m:ℕ):=residualFee w p m/80
theorem rebate_eq(hp:2*p≤w)(m:ℕ):rebate w p m=refund w p m:=by
 have h:80*refund w p m=atEnd w p (antiderivative w m):=by
  exact boundary (fun P R=>stepPoly m P R) _ _ (by
   intro P R he
   rw[he]
   push_cast
   unfold stepPoly antiderivative
   ring) hp
 rw[rebate,residualFee_eq hp,←h]
 omega
def tower(w p:ℕ):= ∑i∈range (w/2-p),triangle (w-2*(p+1+i)+1)
def rowPoly(r:ℤ):=(r+2)*(r+4)*(2*r+3)
def rowTotal(w p:ℕ):ℤ:=
 if 2*(p+1)≤w then
  let r:=w-2*(p+1)
  (↑((r+2)*(r+4)*(2*r+3)):ℤ) - ↑(3*(w%2))
 else 0
theorem rowTotal_eq(hp:2*p≤w):rowTotal w p=atEnd w p rowPoly:=by
 unfold rowTotal atEnd
 split
 next hk=>
  dsimp only
  rw[show(w:ℤ)-2*(p:ℤ)-2= ↑(w-2*(p+1)) by omega,
   show(w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
  unfold rowPoly
  rcases (show w%2=0∨w%2=1 by omega) with h|h<;>rw[h]<;>push_cast<;>ring
 next hk=>
  rw[show p=w/2 by omega,sub_self]
def rows(w p:ℕ):=(rowTotal w p/24).toNat
def tri(n:ℕ):=n*(n+1)/2
theorem tri_eq(n:ℕ):tri n=triangle n:=by
 unfold tri
 have:=triangle_twice n
 omega
theorem rows_eq(hp:2*p≤w):rows w p=tower w p:=by
 have h:24*(tower w p:ℤ)=atEnd w p rowPoly:=by
  rw[tower,Nat.cast_sum]
  refine boundary (fun _ R=>(triangle (R+1):ℤ)) _ _ ?_ hp
  intro P R _
  have hu:2*(triangle (R+1):ℤ)=((R:ℤ)+1)*(R+1+1):=by
   exact_mod_cast triangle_twice (R+1)
  rw[show(24:ℤ)=12*2 by rfl,mul_assoc,hu]
  unfold rowPoly
  ring
 rw[rows,rowTotal_eq hp,←h]
 omega
end Aster71.Hinge
end HingeFast
section HingeShift
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Aster71.Hinge
open Finset
variable{a w p n m k P R v r j b t x z:ℕ}
theorem tail_mono{f g:ℕ→ℕ→ℕ}(C:ℕ)
  (h:∀d t,d≤R→t≤R-d→f d t≤g d t+C):
  (∑d∈range (R+1),∑t∈range (R-d+1),f d t) ≤
   (∑d∈range (R+1),∑t∈range (R-d+1),g d t)+triangle (R+1)*C:=by
 rw[triangle,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun d hd=> ?_
 rw[mem_range] at hd
 have he:(R+1-d)*C=∑_∈range (R-d+1),C:=by
  rw[sum_const,card_range,smul_eq_mul,show R+1-d=R-d+1 by omega]
 rw[he,←sum_add_distrib]
 exact sum_le_sum fun t ht=>h d t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht))
theorem tail_max(hv:m+P+R≤a+v):
  tail a m P R≤triangle (R+1)*triangle (v-1):=by
 have h:tail a m P R≤(∑d∈range (R+1), ∑_t∈range (R-d+1),(0:ℕ)) +
   triangle (R+1)*triangle (v-1):=by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _=> ?_
  rw[zero_add]
  exact(loss_mono _ (by omega:m+P+(R-d)-(a+2*t)≤v)).trans (budget_loss ..)
 simpa only[sum_const_zero,zero_add] using h
theorem tail_shift(hv:m+P+R≤a+v)(hp:3≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-3) R+triangle (R+1)*(v*(j+3-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)
def peak(a w p m:ℕ):=m+w-(a+p+1)
theorem three_shift(hp:3≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-3) (m-j) +
   tower w p*(peak a w p m*(j+3-b)):=by
 rw[correction,correction,tower,show(w-6)/2-(p-3)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
  show p-3+1+i=p+1+i-3 by omega]
 exact tail_shift (by unfold peak;omega) (by omega) hb hj
theorem two_shift(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-2) (m-j) +
   tower w p*(peak a w p m*(j+3-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=three_shift (p:=p+1) (by omega) hw hb hj
 rw[show p+1-3=p-2 by omega] at h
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
end Aster71.Hinge
end HingeShift
section HingePay
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Aster71.Hinge
open Finset Contact
variable{a w p n m k e b r j δ:ℕ}
def budgetTail(a w p m b r j:ℕ):=
 let v:=peak a w p m
 rows w p*(v*(j+3-b)) +
  (if r=2 then tri (w-2*(p+1)+1)*tri (v-1) else 0)
theorem both(hp:3≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=2∨r=3):
  correction a w p m≤correction (a-b) (w-6) (p-r) (m-j)+budgetTail a w p m b r j:=by
 simp only[budgetTail,rows_eq (by omega:2*p≤w),tri_eq]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact two_shift (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (3:ℕ)=2),Nat.add_zero]
   exact three_shift hp (by omega) hb hj
def allowed(a w k p m:ℕ):Bool:=
 decide (2*w≤a∧3*w≤2*m∧m≤a∧(3*(k+1)≤w∧k+2≤p∧2*w≤5*p+4)∧2*p≤w∧w≤2*p+k)
theorem allowed_scope(h:allowed a w k p m=true):Scope a w k p m:=by
 simp only[allowed,decide_eq_true_eq] at h
 obtain⟨ha,hm,hu,hk,hp,hr⟩:=h
 exact⟨ha,hm,hu,hk,hp,hr⟩
def value(a w k p m:ℕ):=12*Trim.price a w k m-rebate w p m
theorem bill_value(h:Scope a w k p m):
  12*(bill a w k p m:ℤ) =
  value a w k p m+12*correction a w p m-12*Trim.errorFix a w k m:=by
 rw[bill_closed h,value,rebate_eq h.cut]
 rcases h with ⟨ha,hm,hu,hk,hp,hr⟩
 rw[Trim.price_eq ha (by omega) (by omega) (by omega)]
 ring
def penalty(a w k m b j:ℕ):=
 Trim.changeFee (w-3*(k+1)) (w-6-3*(k-2+1)) (Trim.arg w m a k)
  (Trim.arg (w-6) (m-j) (a-b) (k-2))
theorem error_shift(b j:ℕ)(hw:6≤w)(hk:2≤k)(a m:ℕ):
  Trim.errorFix (a-b) (w-6) (k-2) (m-j)≤Trim.errorFix a w k m+penalty a w k m b j:=by
 unfold Trim.errorFix penalty
 exact Trim.change_bound (by omega) (by omega)
def approved(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧2≤k∧3≤p∧2*(p+1)≤w∧(r=2∨r=3) ∧
   value a w k p m+12*(penalty a w k m b j+budgetTail a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-6) (k-2) (p-r) (m-j))
theorem approved_le(h:approved a w k p b r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-6) (k-2) (p-r) (m-j):=by
 simp only[approved,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 have u:=both hp hw hb hj hr
 have v:=error_shift b j (by omega:6≤w) hk a m
 omega
def test(a w k p b r m e δ j:ℕ):=approved a w k p b r (m-e*j) δ j
theorem checked{e:ℕ}(h:test a w k p b r m e δ j=true):
  bill a w k p (m-e*j)≤δ+bill (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j):=by
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 exact approved_le h
end Aster71.Hinge
end HingePay
end
section
set_option autoImplicit false
section HingeCrest
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{a w p m k P R C d t n:ℕ}
def units(a m P b:ℕ):=
 ∑i∈range (a-b-P+1),(m-(i+b+P))
def ridge(a m P R:ℕ):=
 ∑b∈range (R+1),units a m P b
theorem ridge_eq(a m P R:ℕ):
  ridge a m P R= ∑t∈range (R+1),units a m P (R-t):=by
 unfold ridge
 refine sum_nbij' (fun b=>R-b) (fun t=>R-t) ?_ ?_ ?_ ?_ ?_
 · intro b _;rw[mem_range];omega
 · intro t _;rw[mem_range];omega
 · intro b hb;rw[mem_range] at hb;omega
 · intro t ht;rw[mem_range] at ht;omega
 · intro b hb;rw[mem_range] at hb;rw[show R-(R-b)=b by omega]
theorem high_head(hp:R≤P)(ha:P+2*R≤a)(hm:a+2*R≤m)(ht:t≤R):
  head a m P R t=units a m P (R-t) +
   (a-(R-t)-P+1)*(P+R-2*t)+triangle t:=by
 have hz:2*t≤P+R:=by omega
 have h₁:=sum_triangle t (a-(R-t)-P+1)
 rw[show t-(a-(R-t)-P+1)=0 by omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at h₁
 rw[←h₁]
 have h₂:(a-(R-t)-P+1)*(P+R-2*t) =
   ∑_i∈range (a-(R-t)-P+1),(P+R-2*t):=by simp
 rw[h₂,head,units,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi;omega
def spread(a P R d t:ℤ):=
 2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)
theorem high_row(hc:R≤C)(ha:2*(2*C+R+3*d)≤a)
  (hm:a+2*(2*C+R+3*d)≤m)(ht:t≤R):
  2*((head a m (C+d) R t:ℤ)-units a m (C+d) (R-t) -
   (∑i∈range (C+R-t),payout a m (C+d) R (i+1) t:ℕ)) =
   spread a (C+d:ℕ) R d t:=by
 have hb:(∑i∈range (C+R-t),payout a m (C+d) R (i+1) t) =
   (C+R-t)*(a+1-(C+d)-t):=by
  have h:=sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
   (f:=fun i=>payout a m (C+d) R (i+1) t)
   (g:=fun _=>a+1-(C+d)-t) (by
    intro i hi;rw[mem_range] at hi;unfold payout;omega)
  rw[h,sum_const,card_range,smul_eq_mul]
 have hu:2*(triangle t:ℤ)=(t:ℤ)*(t+1):=by exact_mod_cast triangle_twice t
 rw[hb,high_head (by omega) (by omega) (by omega) ht,spread]
 push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
  Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
  Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
  Nat.cast_sub (show t≤a+1-(C+d) by omega)]
 linear_combination hu
def piece(a P R d n:ℤ):=
 n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)
def strip(a P R d:ℤ):=
 (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)
theorem spread_sum(a P R d n:ℕ):
  3*(∑t∈range n,spread a P R d t)=piece a P R d n:=by
 induction n with
 | zero=>simp[piece]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold spread piece;ring
theorem high_change(hc:2≤C)(hr:R≤k)(he:k≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:a+2*(2*C+R+3*d)≤m):
  6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d-ridge a m (C+d) R) =
   strip a (C+d:ℕ) R d:=by
 have h:=total_step hc hr he ha (by omega:3*(2*C+R+3*d)≤2*m)
 rw[before_formula hr he,origin_total] at h
 have hs:=spread_sum a (C+d) R d (R+1)
 have hs':piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d:=by
  rw[Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
 rw[hs'] at hs
 have ht:2*((∑t∈range (R+1),head a m (C+d) R t:ℕ) -
   (ridge a m (C+d) R:ℤ)-(countAt a m C R d:ℤ)) =
   ∑t∈range (R+1),spread a (C+d:ℕ) R d t:=by
  rw[ridge_eq,countAt]
  simp only[Nat.cast_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun t th=> ?_
  rw[mem_range] at th
  simpa only[Nat.cast_sum] using high_row (hr.trans he) ha hm (t:=t) (by omega)
 unfold countAt at ht
 omega
end Aster71.Hinge
end HingeCrest
section HingePool
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Aster71.Hinge
open Finset Contact Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom Koala73.Pivot7101
open scoped Classical
variable{a w k p m d c b i R P:ℕ}{x:Shape}
noncomputable def pool(a w k p:ℕ):=(Contact.entries a w k).filter fun x=>x 2+x 3≤p
theorem inside:x∈pool a w k p↔x.degree≤a∧ord x≤w∧x 3≤k∧x 2+x 3≤p:=by
 rw[pool,mem_filter,entry];tauto
theorem pool_full(a w k:ℕ):pool a w k (w/2)=Contact.entries a w k:=by
 ext x;rw[inside,entry,ord_eq];omega
noncomputable def charge(w k p m:ℕ)(x:Shape):=
 Tickets.Joint.fee w k p m (x 0) (x 1) (x 2) (x 3)
theorem bill_eq(hk:3*k≤w)(a p m:ℕ):
  bill a w k p m= ∑x∈pool a w k p,charge w k p m x:=by
 let g:=fun b c d=>if c+d≤p then
  ∑i∈range (a+1-(b+c+d)),Tickets.Joint.fee w k p m i b c d else 0
 have h:Contact.rows w k g= ∑x∈pool a w k p,charge w k p m x:=by
  rw[pool,sum_filter]
  refine Contact.rows_eq fun b c d _ _=> ?_
  have he:∀i,vec i b c d 2+vec i b c d 3=c+d:=fun _=>rfl
  simp only[g,he]
  by_cases ht:c+d≤p
  · simp only[ht,ite_true];rfl
  · simp only[ht,ite_false,sum_const_zero]
 rw[←h]
 simp only[Contact.rows,loop_eq,←sum_filter]
 have hf:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext d;rw[mem_filter,mem_range,mem_range];omega
 rw[hf,bill]
 refine sum_congr rfl fun d _=>sum_congr rfl fun c _=> ?_
 simp only[g]
 split<;>simp_all only[ite_true,ite_false,sum_const_zero]
noncomputable def band(a P R:ℕ)(f:Shape→ℕ):=
 ∑d∈range (R+1), ∑b∈range (R-d+1), ∑i∈range (a-b-P+1),
  f (vec i b (P-d) d)
theorem pool_step(hw:w=2*P+R)(ha:w≤a)(hr:R≤k)(hk:3*k≤w∧k<P)(f:Shape→ℕ):
  (∑x∈pool a w k P,f x) =
   (∑x∈pool a w k (P-1),f x)+band a P R f:=by
 let s:=(Contact.entries a w k).filter fun x=>x 2+x 3=P
 have hs:pool a w k P=pool a w k (P-1) ∪ s:=by
  ext x
  by_cases hx:x∈Contact.entries a w k<;>simp only[s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self]<;>omega
 have hd:Disjoint (pool a w k (P-1)) s:=by
  rw[disjoint_left]
  intro x hx hy
  have hx':=(inside.mp hx).2.2.2
  have hy':=(mem_filter.mp hy).2
  omega
 rw[hs,sum_union hd]
 congr 1
 let g:=fun b c d=>if c+d=P then ∑i∈range (a+1-(b+c+d)),f (vec i b c d) else 0
 have h:Contact.rows w k g= ∑x∈s,f x:=by
  rw[show s=(Contact.entries a w k).filter (fun x=>x 2+x 3=P) from rfl,sum_filter]
  refine Contact.rows_eq fun b c d _ _=> ?_
  have he:∀i,vec i b c d 2+vec i b c d 3=c+d:=fun _=>rfl
  simp only[g,he]
  split<;>simp_all only[ite_true,ite_false,sum_const_zero]
 rw[←h]
 simp only[Contact.rows,loop_eq,←sum_filter]
 have hf:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext d;rw[mem_filter,mem_range,mem_range];omega
 rw[hf,band]
 let F:=fun d=> ∑c∈range ((w-3*d)/2+1),∑b∈range (w-3*d-2*c+1),g b c d
 have hh:(∑d∈range (R+1),F d)= ∑d∈range (k+1),F d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd' he
  rw[mem_range] at hd'
  simp only[mem_range] at he
  refine sum_eq_zero fun c hc=>sum_eq_zero fun b _=> ?_
  rw[mem_range] at hc
  exact if_neg (by omega:¬ c+d=P)
 rw[←hh]
 refine sum_congr rfl fun d hd'=> ?_
 rw[mem_range] at hd'
 unfold F
 rw[sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
  intro c _ hc
  exact sum_eq_zero fun b _=>if_neg (by omega:¬ c+d=P))]
 rw[show w-3*d-2*(P-d)=R-d by omega]
 refine sum_congr rfl fun b hb=> ?_
 rw[mem_range] at hb
 simp only[g,if_pos (by omega:P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]
noncomputable def space(a w k p e n:ℕ):= ∑x∈pool a w k p,(n-e*x.degree)
theorem space_step(hw:w=2*P+R)(ha:w≤a)(hr:R≤k)(hk:3*k≤w∧k<P)(m:ℕ):
  space a w k P 1 m=space a w k (P-1) 1 m +
   ∑d∈range (R+1),ridge a m P (R-d):=by
 rw[space,space,pool_step hw ha hr hk,band]
 refine congrArg (_+·) (sum_congr rfl fun d hd=>
  sum_congr rfl fun b _=>sum_congr rfl fun i _=> ?_)
 rw[mem_range] at hd
 rw[one_mul,deg_eq]
 change m-(i+b+(P-d)+d)=m-(i+b+P)
 omega
end Aster71.Hinge
end HingePool
section HingeBalance
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset Contact
variable{a w p m k P R C d t n:ℕ}
def primitive(a P R n:ℤ):=
 n*(-n+R+1)*(-n+R+2)*(3*P-3*a-n+R-3)
theorem strip_sum(hn:n≤R+1)(a P:ℕ):
  ∑d∈range n,strip a P (R-d:ℕ) d=primitive a P R n:=by
 induction n with
 | zero=>simp[primitive]
 | succ n ih=>
  rw[sum_range_succ,ih (by omega),Nat.cast_sub (by omega:n≤R),Nat.cast_succ]
  unfold primitive strip;ring
theorem strip_zero(R a P:ℕ):
  ∑d∈range (R+1),strip a P (R-d:ℕ) d=0:=by
 rw[strip_sum le_rfl,Nat.cast_add,Nat.cast_one]
 unfold primitive;ring
theorem high_d(hw:w=2*P+R)(ha:2*w≤a)(hm:a+2*w≤m)(hr:R≤k)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))
  (hd:d≤R):
  6*((face a w k P m d:ℤ)-face a w k (P-1) m d-ridge a m P (R-d)) =
   strip a P (R-d:ℕ) d:=by
 have h:=high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
  (by omega) (by omega) (by omega) (by omega) (by omega)
 have hf:=face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 have hg:=face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h hf
 rw[show P-d-1+d=P-1 by omega] at hg
 rw[hf,hg,h]
theorem high_p(hw:w=2*P+R)(ha:2*w≤a)(hm:a+2*w≤m)(hr:R≤k)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P)):
  bill a w k P m=bill a w k (P-1) m + ∑d∈range (R+1),ridge a m P (R-d):=by
 let g:=fun d=>(face a w k P m d:ℤ)-face a w k (P-1) m d
 have hs:(∑d∈range (R+1),g d)= ∑d∈range (k+1),g d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd he
  simp only[mem_range] at hd he
  unfold g
  rw[unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
 have hu:(bill a w k P m:ℤ)-bill a w k (P-1) m= ∑d∈range (R+1),g d:=by
  rw[hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
 have hv:6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
   (∑d∈range (R+1),ridge a m P (R-d):ℕ))=0:=by
  rw[hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,←strip_zero R a P]
  exact sum_congr rfl fun d hd=>high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
 omega
theorem balanced(ha:2*w≤a)(hm:a+2*w≤m)(hk:(3*k≤w∧k+2≤p∧2*w≤5*p+4))
  (hp:2*p≤w)(hr:w≤2*p+k)(h:cost a w k m≤columns a w k 1 m):
  bill a w k p m≤ space a w k p 1 m:=by
 have aux:∀n,p≤n→2*n≤w →
   (bill a w k n m≤space a w k n 1 m↔bill a w k p m≤space a w k p 1 m):=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>exact fun _=>Iff.rfl
  | succ n hn ih=>
   intro he
   have hw:w=2*(n+1)+(w-2*(n+1)):=by omega
   have h₁:=high_p (k:=k) hw ha hm (by omega) (by exact⟨by omega,by omega,by omega,by omega⟩)
   have h₂:=space_step (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
   rw[h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
   exact ih (by omega)
 apply(aux (w/2) (by omega) (by omega)).mp
 rw[last_bill (by omega),space,pool_full]
 exact h
end Aster71.Hinge
end HingeBalance
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Clipped
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure MeterC(b u a w z m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:2≤z
 high:∃n,m≤n∧BalancedC (a-b) (w-u) (z-2) n
 localFee:∀j≤b+u,
  cost a w z (m-e*j)≤δ+cost (a-b) (w-u) (z-2) (m-(e+1)*j)
variable{δ:ℕ}
theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z m e δ)
  (hh:H∈box k H.totalDegree (Raw.index H) 2)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((physical k a w z d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap hp hb (show m-e*j-j≤t by omega)
  (physical k a w z d n) phys_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈physical k a w z d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem in_reserveC:F∈reserveC pin msg μ H a w z d n↔
  F∈physical k a w z d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z d n≤physical k a w z d n:=
 fun _ hf=>hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z d n):=
 Submodule.finiteDimensional_of_le reserve_leC
variable[Fintype ι]
theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z m e δ)
  (hh:H∈box k H.totalDegree (Raw.index H) 2)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  columns a w z d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z d n):=by
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w z d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hh hH (hp i) d n
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def rackC(k:Type)[Field k](l a w z:ℕ):=Banner.palette l (box k a w z)
theorem in_rackC:P∈rackC k l a w z↔
  P.natDegree≤l∧ ∀i,P.coeff i∈box k a w z:=mem_palette
theorem rackC_le:rackC k l a w z≤rack k l a w:=
 palette_mono le_rfl (fun _ h=>(caps.mp h).1)
theorem rack_productC(hF:F∈box k b u r)(hP:P∈rackC k l a w z):
  LC F*P∈rackC k l (b+a) (u+w) (r+z):=by
 obtain⟨hd,h⟩:=in_rackC.mp hP
 refine in_rackC.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem rack_constC(D:Polynomial k)(hP:P∈rackC k l a w z):
  LC (cc D)*P∈rackC k l a w z:=by
 simpa only[zero_add] using rack_productC (const_box (a:=0) (w:=0) D) hP
theorem rack_cC(hF:F∈box k a w z):LC F∈rackC k 0 a w z:=by
 refine in_rackC.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem rack_xC(hP:P∈rackC k l a w z):P*LV∈rackC k (l+1) a w z:=by
 obtain⟨hd,hf⟩:=in_rackC.mp hP
 refine in_rackC.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem rack_lineC(hP:P∈rackC k l a w z)(A B:Polynomial k):
  P*line A B∈rackC k (l+1) a w z:=by
 have h₁:=rack_constC A (rack_xC hP)
 have h₂:=rack_constC B hP
 rw[Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:rackC k l a w z≤rackC k (l+1) a w z:=palette_mono (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem rack_line_powC(hP:P∈rackC k l a w z)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈rackC k (l+i) a w z:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact rack_lineC ih A B
theorem polar_rackC(hP:P∈rackC k l a w z)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈rackC k l a w z:=by
 obtain⟨hd,hf⟩:=in_rackC.mp hP
 rw[polar_sum hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem stable_axis(A:Axis k)(P:Labels k)(hp:P∈rackC k l a w z):
  A.swap l P∈rackC k l a w z:=
 polar_rackC hp _ _ _ _
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem tag_past(hP:P∈rackC k l a w z)(i:ℕ):
  WeightCap tag z ((Polynomial.taylor (xx 0) P).coeff i):=by
 rw[Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply WeightCap.sum
 intro j _
 rw[Polynomial.hasseDeriv_coeff]
 have hf:=(caps.mp ((in_rackC.mp hP).2 (j+i))).2
 have hc:WeightCap tag 0 (((j+i).choose i:ℕ):Form k):=by
  rw[←map_natCast (MvPolynomial.C (σ:=Coord) (R:=Polynomial k))]
  exact WeightCap.const _
 have hv:WeightCap tag 0 (xx 0:Form k):=WeightCap.var 0
 exact((hc.mul hf).mul (hv.pow j)).mono (by omega)
theorem divisible_x3(F:Form k)(D:Polynomial k)(t:ℕ):
  cc D∣(xx 3:Form k)^t*F↔cc D∣F:=by
 constructor
 · intro h
   rw[C_dvd_iff_dvd_coeff] at h ⊢
   intro x
   have hh:=h (Finsupp.single 3 t+x)
   rwa[MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul,one_mul] at hh
 · intro hd;exact dvd_mul_of_dvd_right hd _
theorem pole_raised(S:Labels k)(D:Polynomial k)(b t:ℕ):
  LC (xx 3^t)*S∈atPole D b↔S∈atPole D b:=by
 rw[at_iff,at_iff]
 simp only[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
  ←map_pow,divisible_x3]
theorem split_cancellation(hP:P∈rackC k l a w z)
  (he:P-LC (xx 3^(z+1))*S∈atPole D b):P∈atPole D b:=by
 rw[at_iff] at he ⊢
 intro i hi
 have hv:=he i hi
 rw[map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_sub,
  Polynomial.coeff_C_mul,←map_pow,C_dvd_iff_dvd_coeff] at hv
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro x
 by_cases ht:x 3≤z
 · specialize hv x
   have hn:¬ Finsupp.single (3:Coord) (z+1)≤x:=by
    intro h
    have hh:=h 3
    simp only[Finsupp.single_eq_same] at hh
    omega
   rw[MvPolynomial.coeff_sub,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn,sub_zero] at hv
   exact hv
 · have hh:x∉((Polynomial.taylor (xx 0) P).coeff i).support:=
    fun hx=>ht (by rw[←tag_eq];exact tag_past hP i x hx)
   rw[notMem_support_iff.mp hh]
   exact dvd_zero _
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Aster71.Trim
theorem mono_in_box(hx:x∈Contact.entries a w z)(A:Polynomial k):
  MvPolynomial.monomial x A∈box k a w z:=by
 refine mem_box.mpr fun y hy=> ?_
 have he:y=x:=mem_singleton.mp (support_monomial_subset hy)
 rwa[he]
theorem raise_rack(ha:z≤a)(hw:3*z≤w)(hP:P∈rack k l (a-z) (w-3*z)):
  LC (xx 3^z)*P∈rack k l a w:=by
 have hx:Finsupp.single 3 z∈Contact.entries z (3*z) (3*z):=by
  rw[entry,ord_eq,Finsupp.degree_single]
  norm_num[Finsupp.single_apply]
  omega
 have ht:(xx 3:Form k)^z∈box k z (3*z) (3*z):=by
  rw[MvPolynomial.X_pow_eq_monomial]
  exact mono_in_box hx _
 have hd:=rack_product ht hP
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hd
theorem const_power(hF:F∈box k a w z)(hi:i≤l):
  LC F*LV^i∈rackC k l a w z:=by
 have hh:LC F*LV^i∈rackC k (0+i) a w z:=by
  clear hi
  induction i with
  | zero=>rw[pow_zero,mul_one];exact rack_cC hF
  | succ i ih=>
   rw[pow_succ,←mul_assoc,←Nat.add_assoc]
   exact rack_xC ih
 exact palette_mono (by omega:0+i≤l) le_rfl hh
theorem loose_eq:rackC k l a w w=rack k l a w:=rfl
def raised(k:Type)[Field k](l a w j:ℕ):Submodule k (Labels k):=
 (rack k l (a-j) (w-3*j)).map (LinearMap.mulLeft k (Polynomial.C ((MvPolynomial.X 3:Form k)^j)))
theorem rack_sum(k:Type)[Field k](l:ℕ)(ha:z+1≤a)(hw:3*(z+1)≤w):
  rack k l a w=rackC k l a w z⊔raised k l a w (z+1):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hd,hf⟩:=in_rack.mp hP
   rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
   refine Submodule.sum_mem _ fun i hi=> ?_
   have hi':=Nat.le_of_lt_succ (mem_range.mp hi)
   have hh:=hf i
   generalize P.coeff i=F at hh ⊢
   rw[F.as_sum,map_sum,sum_mul]
   refine Submodule.sum_mem _ fun x hx=> ?_
   obtain⟨hd',ho,_⟩:=entry.mp (mem_box.mp hh x hx)
   by_cases ht:x 3≤z
   · exact Submodule.mem_sup_left (const_power
      (mono_in_box (entry.mpr ⟨hd',ho,ht⟩) _) hi')
   · apply Submodule.mem_sup_right
     let y:=Trim.sub3 (z+1) x
     have hxy:Trim.add3 (z+1) y=x:=Trim.nc0z x (by omega)
     have hy:y∈Contact.entries (a-(z+1)) (w-3*(z+1)) (w-3*(z+1)):=by
      have h₁:=Trim.add3_degree y (z+1)
      have h₂:=Trim.add3_order y (z+1)
      rw[hxy] at h₁ h₂
      have:=ord_eq y
      rw[entry]
      omega
     refine⟨_,const_power (mono_in_box hy (F.coeff x)) hi',?_⟩
     rw[LinearMap.mulLeft_apply,←mul_assoc,←Polynomial.C_mul,mul_comm ((MvPolynomial.X 3:Form k)^(z+1)),←monomial_add_single]
     unfold Trim.add3 at hxy
     rw[hxy]
 · refine sup_le rackC_le ?_
   rintro _ ⟨S,hS,rfl⟩
   exact raise_rack ha hw hS
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def shortPole(D:Polynomial k)(l a w z b:ℕ):=
 (rackC k l a w z).map (testPole D b)
def longPole(D:Polynomial k)(l a w z b:ℕ):=
 (raised k l a w z).map (testPole D b)
theorem short_le:shortPole D l a w z b≤poleImage D l a w b:=
 Submodule.map_mono rackC_le
theorem long_le(ha:z≤a)(hw:3*z≤w):longPole D l a w z b≤poleImage D l a w b:=by
 apply Submodule.map_mono
 rintro _ ⟨P,hP,rfl⟩
 exact raise_rack ha hw hP
theorem long_rank(D:Polynomial k)(l a w z b:ℕ):
  finrank k (longPole D l a w z b)=finrank k (poleImage D l (a-z) (w-3*z) b):=by
 let V:=rack k l (a-z) (w-3*z)
 let θ:Labels k →ₗ[k] Labels k:=LinearMap.mulLeft k (LC (xx 3^z))
 let f:=testPole D b
 have h (S:Labels k):(f.comp θ) S=0↔f S=0:=by
  change testPole D b (LC (xx 3^z)*S)=0↔testPole D b S=0
  exact pole_eq_zero.trans ((pole_raised S D b z).trans pole_eq_zero.symm)
 have he:=Contact.same_rank V (f.comp θ) f h
 rw[Submodule.map_comp] at he
 exact he
theorem short_separate(D:Polynomial k)(l a w z b:ℕ):
  Disjoint (shortPole D l a w z b) (longPole D l a w (z+1) b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨_,⟨S,hS,rfl⟩,he⟩
 rw[LinearMap.mulLeft_apply] at he
 rw[pole_eq_zero]
 apply split_cancellation (S:=S) hP
 rw[←pole_eq_zero,map_sub,he,sub_self]
theorem short_rank(hD:0<D.natDegree)(ha:z+1≤a)(hw:3*(z+1)≤w)(l b:ℕ):
  finrank k (poleImage D l a w b)=finrank k (shortPole D l a w z b) +
   finrank k (poleImage D l (a-(z+1)) (w-3*(z+1)) b):=by
 haveI:Module.Finite k (poleImage D l a w b):=pole_finite hD l a w b
 haveI:Module.Finite k (shortPole D l a w z b):=
  Submodule.finiteDimensional_of_le short_le
 haveI:Module.Finite k (longPole D l a w (z+1) b):=
  Submodule.finiteDimensional_of_le (long_le ha hw)
 have hs:poleImage D l a w b =
   shortPole D l a w z b⊔longPole D l a w (z+1) b:=by
  rw[poleImage,rack_sum k l ha hw,Submodule.map_sup];rfl
 rw[hs,add_dim _ _ (short_separate ..),long_rank]
end
end
end Aster71.Clipped
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Clipped
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Aster71.Biv
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def mass(a w z:ℕ):=(Contact.entries a w z).card
def degC(a w z:ℕ):= ∑x∈Contact.entries a w z,x.degree
def derC(a w z:ℕ):= ∑x∈Contact.entries a w z,(x 1+x 2+x 3)
def poleC(a w z:ℕ):=poleBox a w-poleBox (a-(z+1)) (w-3*(z+1))
structure Fits(a w z:ℕ):Prop where
 tall:w≤a
 deep:3*(z+1)≤w
 proper:poleFast (a-(z+1)) (w-3*(z+1))≤poleFast a w
theorem Fits.small(h:Fits a w z):w-3*(z+1)≤a-(z+1):=by
 have:=h.tall
 omega
theorem Fits.first(h:Fits a w z):z<a:=by
 have:=h.deep
 have:=h.tall
 omega
theorem Fits.mass_sum(h:Fits a w z):
  sizeBox a w=mass a w z+sizeBox (a-(z+1)) (w-3*(z+1)):=by
 simpa only[sum_const,smul_eq_mul,mul_one,Nat.sub_sub,mass,sizeBox] using
  Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first
   (fun _=>(1:ℕ))
theorem Fits.deg_sum(h:Fits a w z):
  degBox a w=degC a w z+(degBox (a-(z+1)) (w-3*(z+1)) +
   (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))):=by
 rw[degBox,Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
 simp only[Trim.add3_degree,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,degC,degBox,sizeBox]
 ring
theorem der_raise(x:Shape)(j:ℕ):
  Trim.add3 j x 1+Trim.add3 j x 2+Trim.add3 j x 3=x 1+x 2+x 3+j:=by
 rw[Trim.slot3]
 simp only[Trim.add3,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega
theorem Fits.der_sum(h:Fits a w z):
  derBox a w=derC a w z+(derBox (a-(z+1)) (w-3*(z+1)) +
   (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))):=by
 rw[derBox,Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
 simp only[der_raise,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,derC,derBox,sizeBox]
 ring
theorem Fits.pole_sum(h:Fits a w z):
  poleBox a w=poleC a w z+poleBox (a-(z+1)) (w-3*(z+1)):=by
 rw[poleC,pole_fast h.tall,pole_fast h.small,Nat.sub_add_cancel h.proper]
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Aster71.Biv
theorem rankC(hD:0<D.natDegree)(h:Fits a w z)(ha:a≤b)(hb:b≤l):
  finrank k (shortPole D l a w z b)+D.natDegree*((l+1)*degC a w z)=
   D.natDegree*((l+1)*(b*mass a w z+derC a w z)+poleC a w z):=by
 have hf:=full_rank hD h.tall ha hb
 have ht:=full_rank hD h.small ((Nat.sub_le _ _).trans ha) hb
 rw[short_rank hD h.first h.deep,h.deg_sum,h.mass_sum,h.der_sum,h.pole_sum] at hf
 ring_nf at hf ht ⊢
 omega
def massC(a w z:ℕ):=
 massFast a w-massFast (a-(z+1)) (w-3*(z+1))
def fullC(a w z:ℕ):=
 degFast a w-(degFast (a-(z+1)) (w-3*(z+1)) +
  (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
def partC(a w z:ℕ):=
 derFast a w-(derFast (a-(z+1)) (w-3*(z+1)) +
  (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
def extraC(a w z:ℕ):=
 poleFast a w-poleFast (a-(z+1)) (w-3*(z+1))
theorem Fits.massC(h:Fits a w z):mass a w z=Clipped.massC a w z:=by
 rw[Clipped.massC,←mass_fast h.tall,←mass_fast h.small,h.mass_sum,Nat.add_sub_cancel]
theorem Fits.fullC(h:Fits a w z):degC a w z=Clipped.fullC a w z:=by
 rw[Clipped.fullC,←deg_fast h.tall,←deg_fast h.small,←mass_fast h.small,h.deg_sum,Nat.add_sub_cancel]
theorem Fits.partC(h:Fits a w z):derC a w z=Clipped.partC a w z:=by
 rw[Clipped.partC,←der_fast h.tall,←der_fast h.small,←mass_fast h.small,h.der_sum,Nat.add_sub_cancel]
theorem Fits.extraC(h:Fits a w z):poleC a w z=Clipped.extraC a w z:=by
 rw[Clipped.extraC,poleC,pole_fast h.tall,pole_fast h.small]
theorem linear_lowerC(a w z d n:ℕ):
  n*mass a w z≤Contact.columns a w z d n+d*degC a w z:=by
 rw[mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem linear_exactC(hn:d*a≤n)(w z:ℕ):
  n*mass a w z=Contact.columns a w z d n+d*degC a w z:=by
 rw[mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem stretchC(hh:H∈box k c u 2)(hc:c≤a)(hu:u≤w)(hz:2≤z)
  (hP:P∈rackC k l (a-c) (w-u) (z-2)):LC H*P∈rackC k l a w z:=by
 have hx:=rack_productC hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz] at hx
theorem phys_relax:physical k a w z d n≤physical k a w w d n:=
 fun _ hf=>relax hf
def store(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)
  (π:Labels k →ₗ[k] Labels k)(l a w z d n:ℕ):=
 curtail (k:=k) (M:=Labels k) (atPole D a)
  (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (Banner.palette l (reserveC pin msg μ H a w z d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_store:P∈store pin msg μ H D π l a w z d n↔
  P∈Banner.palette l (reserveC pin msg μ H a w z d n) ∧
   ∃S∈rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2),π P-LC H*S∈atPole D a:=by
 unfold store
 exact in_curtail (M:=Labels k) (atPole D a)
  (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (Banner.palette l (reserveC pin msg μ H a w z d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem store_le:store pin msg μ H D π l a w z d n≤Banner.palette l (physical k a w z d n):=
 fun _ hp=>palette_mono le_rfl reserve_leC (in_store.mp hp).1
theorem store_sub:store pin msg μ H D π l a w z d n≤archive pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=in_store.mp hp
 refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,rackC_le hS,he⟩
 intro F hF
 exact⟨phys_relax hF.1,hF.2⟩
instance store_finite:Module.Finite k (store pin msg μ H D π l a w z d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub
theorem short_finite(hD:0<D.natDegree)(l a w z b:ℕ):
  Module.Finite k (shortPole D l a w z b):=by
 haveI:=pole_finite hD l a w b
 exact Submodule.finiteDimensional_of_le (K:=k) short_le
theorem store_rank(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:2≤z)
  (ht:H∈box k H.totalDegree (Raw.index H) 2)
  (hp:∀P∈rackC k l a w z,π P∈rackC k l a w z)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserveC pin msg μ H a w z d n)+
    finrank k (shortPole D l (a-H.totalDegree) (w-Raw.index H) (z-2) a) ≤
   finrank k (shortPole D l a w z a)+finrank k (store pin msg μ H D π l a w z d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (rackC k l a w z) (atPole D a)
  (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (Banner.palette l (reserveC pin msg μ H a w z d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (short_finite hD l a w z a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_leC.trans phys_le) hP))
 have h₄:=h₃ (fun P hP=>stretchC ht ha hw hz hP)
 have h₅:=h₄ (fun P=>pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←palette_dim]
 exact h₅
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC(l a w z b u n L h:ℕ):=
 (l+1)*(n*mass a w z+L*mass (a-b) (w-u) (z-2)+131071*degC (a-b) (w-u) (z-2)+
  h*derC (a-b) (w-u) (z-2))+h*poleC (a-b) (w-u) (z-2)
def debitC(l a w z b u n h δ c:ℕ):=
 (l+1)*(n*mass (a-b) (w-u) (z-2)+131071*degC a w z+h*derC a w z+262144*δ+c)+h*poleC a w z
theorem residual_columnsC{L:ℕ}(hn:L+131071*(a-b)≤n)(w z h:ℕ):
  (n+h*a)*mass (a-b) w z =
   columns (a-b) w z (131071+h) (n+h*a-L)+(131071+h)*degC (a-b) w z+L*mass (a-b) w z:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem archive_surplusC(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:Fits a w z)(hw:Fits (a-H.totalDegree) (w-Raw.index H) (z-2))(hl:a≤l)
  (ht:H∈box k H.totalDegree (Raw.index H) 2)
  (hp:∀P∈rackC k l a w z,π P∈rackC k l a w z)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:MeterC H.totalDegree (Raw.index H) a w z m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (z-2)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-2) h
 have h₃:=rankC hD ha le_rfl hl
 have h₄:=rankC hD hw (Nat.sub_le _ _) hl
 have h₅:=reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (mass a w z) (mass (a-b) (w-u) (z-2))
  (degC a w z) (degC (a-b) (w-u) (z-2)) (derC a w z) (derC (a-b) (w-u) (z-2))
  (poleC a w z) (poleC (a-b) (w-u) (z-2)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def endWeight{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=weightedTotalDegree tag F
theorem endWeight_eq{B:Type} [CommSemiring B](F:MvPolynomial Coord B):
  endWeight F=F.degreeOf 3:=by
 rw[endWeight,weightedTotalDegree,degreeOf_eq_sup]
 simp only[tag_eq]
theorem clipped_box:F∈box k a w z↔
  F.totalDegree≤a∧Raw.index F≤w∧endWeight F≤z:=by
 rw[caps,full_box,endWeight,weightedTotalDegree,Finset.sup_le_iff]
 exact and_assoc
def multipleC(H:Form k)(a w z d n:ℕ):=
 (physical k (a-H.totalDegree) (w-Raw.index H) (z-2) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z d n):=by
 unfold multipleC
 infer_instance
theorem multiple_dimC(H:Form k)(a w z d n:ℕ):
  finrank k (multipleC H a w z d n) ≤
   columns (a-H.totalDegree) (w-Raw.index H) (z-2) d (n-altitude d H):=by
 rw[←physical_dim k]
 exact Submodule.finrank_map_le ..
theorem factor_physicalC(ht:endWeight H=2)(hF:F∈physical k a w z d n)(hd:H∣F):
  F∈multipleC H a w z d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(physical_iff hn).mp hF
 rw[clipped_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
  endWeight_eq,degreeOf_mul_eq h₁ h₂,←endWeight_eq H,←endWeight_eq G,ht] at hb
 rw[altitude_mul h₁ h₂] at hh
 refine⟨G,(physical_iff (by omega)).mpr ⟨clipped_box.mpr ⟨by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (Labels k)}
theorem layer_stopC(htop:endWeight H=2)(hv:V≤Banner.palette l (physical k a w z d n))
  (hh:∀P∈layer V H l a w d n r,LC H∣P):
  finrank k (layer V H l a w d n r)≤(l+1)*columns (a-H.totalDegree)
   (w-Raw.index H) (z-2) d (n-Raw.altitude d H):=by
 have he:layer V H l a w d n r≤Banner.palette l (multipleC H a w z d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physicalC htop (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dimC ..)
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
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
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}
theorem sieveC[Module.Finite k V](hz:faithful H E ρ)(htop:endWeight H=2)(hv:V≤Banner.palette l (physical k a w z d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (z-2) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E ρ (layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl phys_relax)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due w (fun t=>(l+1)*fees t) bdr) (m:=bdr w) hz
  (fun r _=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hv hs)))
end
end
end Aster71.Clipped
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def tag(i:Coord):ℕ:=if i=2∨i=3 then 1 else 0
theorem tag_eq(x:Shape):Finsupp.weight tag x=x 2+x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,tag,Fin.sum_univ_succ]
def cell(k:Type)[Field k](a w z q₀:ℕ):Submodule k (Form k):=
 (restrictSupport (Polynomial k) (↑(Hinge.pool a w z q₀):Set Shape)).restrictScalars k
theorem member:F∈cell k a w z q₀↔ ∀x∈F.support,x∈Hinge.pool a w z q₀:=
 mem_restrictSupport_iff (Polynomial k)
theorem caps:F∈cell k a w z q₀↔F∈box k a w z∧WeightCap tag q₀ F:=by
 constructor
 · intro hf
   constructor
   · exact mem_box.mpr fun x hx=>(Finset.mem_filter.mp (member.mp hf x hx)).1
   intro x hx
   rw[tag_eq]
   exact(Finset.mem_filter.mp (member.mp hf x hx)).2
 · rintro ⟨hf,hg⟩
   exact member.mpr fun x hx=>Finset.mem_filter.mpr ⟨mem_box.mp hf x hx,
    by rw[←tag_eq];exact hg x hx⟩
theorem stable_cap{g:Form k →ₐ[Polynomial k] Form k}
  (hg:Contact.Stable g)(hF:F∈cell k a w z q₀):g F∈cell k a w z q₀:=by
 rw[caps] at hF ⊢
 refine⟨Clipped.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[tag_eq]
   rw[ord_eq] at hw
   rw[deg_eq] at hd
   by_cases hi:i=2∨i=3
   · rw[tag,if_pos hi];omega
   have hi':i.val≤1:=(by decide:∀j:Fin 4, ¬(j=2∨j=3)→j.val≤1) i hi
   rw[tag,if_neg hi];omega
theorem product(hF:F∈cell k a w z q₀)(hG:G∈cell k b u l r₀):
  F*G∈cell k (a+b) (w+u) (z+l) (q₀+r₀):=by
 rw[caps] at hF hG ⊢
 exact⟨Clipped.product hF.1 hG.1,hF.2.mul hG.2⟩
theorem series_cap{g:Shape→ℕ}(hf:F∈seriesSpace k (Hinge.pool a w z q₀) g):
  F∈cell k a w z q₀:=
 member.mpr fun x hx=>(series_mem.mp hf x hx).1
theorem relax{g:Shape→ℕ}(hf:F∈seriesSpace k (Hinge.pool a w z q₀) g):
  F∈seriesSpace k (Contact.entries a w w) g:=
 Clipped.relax (series_mem.mpr fun x hx=>
  ⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩)
theorem normal_cap(α β:k)(s₀:Scales k)(hF:F∈cell k a w z q₀):
  normalized α β s₀ F∈cell k a w z q₀:=
 stable_cap (g:=dilation α 0) (dilation_stable α 0)
  (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
section DoubleUpper
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
def marks(a w l q₀ m:ℕ):=
 (Hinge.pool a w l q₀).sigma (fun x=>range (Hinge.charge w l q₀ m x))
def amount(a w l q₀ m:ℕ):=
 ∑x∈Hinge.pool a w l q₀,Hinge.charge w l q₀ m x
theorem mark_count(a w l q₀ m:ℕ):(marks a w l q₀ m).card=amount a w l q₀ m:=by
 simp[marks,card_sigma,amount]
def targets(α:k)(a w l q₀ m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(marks a w l q₀ m)=>col α m j.val.1 j.val.2)
instance target_finite:Module.Finite k (targets α a w l q₀ m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem target_bound(α:k)(a w l q₀ m:ℕ):
  finrank k (targets α a w l q₀ m)≤amount a w l q₀ m:=by
 rw[targets,←mark_count,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem mark_mem(hx:x∈Hinge.pool a w l q₀)(hi:i<Hinge.charge w l q₀ m x)(α:k):
  col α m x i∈targets α a w l q₀ m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_in(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀):project α m ((unitJet α).raw h a b c d)∈targets α n w l q₀ m:=by
 let q:=a+b+c+d
 let U:=(targets α n w l q₀ m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 have hz:∀v,(unitJet α).t^m∣v→v∈V:=by
  intro v hv
  change project α m (homogeneousComponent q v)∈targets α n w l q₀ m
  have hh:project α m (homogeneousComponent q v)=0:=by
   rw[project_zero]
   change lineX α^m∣v at hv
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
   intro i
   rw[coeff_homogeneousComponent]
   split
   · exact hv i
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤q₀→h<Tickets.Joint.fee w l q₀ m a b c d →
   (unitJet α).raw h a b c d∈V:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈targets α n w l q₀ m
  rw[homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    exact mark_mem (x:=vec a b c d) (Hinge.inside.mpr
     ⟨by rw[deg_eq];exact he ▸ ha,by rw[ord_eq];exact hw,hd,hc⟩) hh α
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.Joint.reduce (h:=h) (a:=a) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈targets α n w l q₀ m at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α n w l q₀ m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_in α h m ha hw hd hc)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem times(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w l q₀ m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd hc
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem term_in(α β:k)(m:ℕ)(hx:x∈Hinge.pool a w l q₀)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α a w l q₀ m:=by
 obtain⟨ha,hw,hl,hc⟩:=Hinge.inside.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
  Matrix.head_cons,Matrix.tail_cons]
 have ht:=times α β m ha hw hl hc (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def area(α β:k)(a w l q₀ m:ℕ):Submodule k (Image α m):=
 (cell k a w l q₀).map (channel α β m)
theorem area_le(α β:k)(a w l q₀ m:ℕ):
  area α β a w l q₀ m≤targets α a w l q₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>term_in α β m (member.mp hF x hx) _
instance area_finite:Module.Finite k (area α β a w l q₀ m):=
 Module.Finite.of_injective (Submodule.inclusion (area_le ..))
  (Submodule.inclusion_injective _)
theorem area_bound(α β:k)(a w l q₀ m:ℕ):
  finrank k (area α β a w l q₀ m)≤amount a w l q₀ m:=
 (Submodule.finrank_mono (area_le ..)).trans (target_bound ..)
end Aster71.DoubleCut
end
end
end DoubleUpper
section DoubleRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
abbrev PairedC(k:Type) [Field k] (a w z q₀ m:ℕ):=
 seriesSpace k (Hinge.pool a w z q₀) ord×seriesSpace k (Hinge.pool a w z q₀) (rest m)
def registerC(α β:k)(s₀:Scales k)(a w z q₀ m:ℕ):
  PairedC k a w z q₀ m →ₗ[k] Form k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem register_applyC(α β:k)(s₀:Scales k)(v:PairedC k a w z q₀ m):
  registerC α β s₀ a w z q₀ m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem paired_dimC(k:Type)[Field k](z q₀:ℕ)(hm:a+2*w≤ m):
  finrank k (PairedC k a w z q₀ m)=Hinge.space a w z q₀ 1 m:=by
 letI:Module.Free k (seriesSpace k (Hinge.pool a w z q₀) ord):=Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) ord)
 letI:Module.Free k (seriesSpace k (Hinge.pool a w z q₀) (rest m)):=Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) (rest m))
 unfold PairedC
 rw[Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,Hinge.space]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=Hinge.inside.mp hx
 rw[rest,one_mul]
 omega
theorem high_lowerC[CharP k 2130706433](α β:k)(z q₀:ℕ)(hm:a+2*w≤ m):
  Hinge.space a w z q₀ 1 m≤finrank k (area α β a w z q₀ m):=by
 obtain⟨s₀⟩:=scales_exist k
 let f:=(channel α β m).comp (registerC α β s₀ a w z q₀ m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:registerC α β s₀ a w z q₀ m v∈LinearMap.ker (channel α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤area α β a w z q₀ m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨registerC α β s₀ a w z q₀ m v,Submodule.add_mem _ (series_cap v.1.property)
   (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ hm] at h
 exact h
def BalancedC(a w z q₀ n:ℕ):=
 a+2*w≤n∧amount a w z q₀ n≤Hinge.space a w z q₀ 1 n
def columnListC(α:k)(a w z q₀ m:ℕ)(j: ↥(marks a w z q₀ m)):=
 col α m j.val.1 j.val.2
theorem loss_incC(hm:m≤n)(w z q₀:ℕ)(x:Shape):Hinge.charge w z q₀ m x≤Hinge.charge w z q₀ n x:=
 Nat.sub_le_sub_right hm _
variable[CharP k 2130706433]
theorem BalancedC.full(h:BalancedC a w z q₀ n)(α β:k):
  area α β a w z q₀ n=targets α a w z q₀ n:=
 Submodule.eq_of_le_of_finrank_le (area_le ..)
  ((target_bound ..).trans (h.2.trans (high_lowerC α β z q₀ h.1)))
theorem BalancedC.free(h:BalancedC a w z q₀ n)(α:k):
  LinearIndependent k (columnListC α a w z q₀ n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(marks a w z q₀ n)≤finrank k (targets α a w z q₀ n)
 rw[Fintype.card_coe,mark_count,←h.full α α]
 exact h.2.trans (high_lowerC α α z q₀ h.1)
theorem BalancedC.smaller(h:BalancedC a w z q₀ n)(hm:m≤n)(α β:k):
  area α β a w z q₀ m=targets α a w z q₀ m:=by
 apply le_antisymm (area_le ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=mark_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,project_smaller hm he⟩
def liftColumnC(a w z q₀:ℕ)(hm:m≤n)(j: ↥(marks a w z q₀ m)):
  ↥(marks a w z q₀ n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<Hinge.charge w z q₀ n j.val.1
  unfold Hinge.charge Tickets.Joint.fee at hh ⊢
  omega⟩
theorem column_injC(a w z q₀:ℕ)(hm:m≤n):
  Function.Injective (liftColumnC a w z q₀ hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
theorem carry_eqC(α:k)(hm:m≤n)(j: ↥(marks a w z q₀ m)):
  columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) =
   project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2):=by
 rw[←colForm_add]
 rfl
theorem lift_relationC(hm:m≤n)(c: ↥(marks a w z q₀ m)→k)
  (hc: ∑j,c j•columnListC α a w z q₀ m j=0):
  ∑j,c j•columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j)=0:=by
 let u (j: ↥(marks a w z q₀ m)):=colForm α j.val.1 j.val.2
 have h₀:=(project_rows α m c u).mp hc
 simp_rw [carry_eqC]
 apply(project_rows α n c (fun j=>lineX α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
theorem BalancedC.independent(h:BalancedC a w z q₀ n)(hm:m≤n)(α:k):
  LinearIndependent k (columnListC α a w z q₀ m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (column_injC a w z q₀ hm)) c (lift_relationC hm c hc)
theorem BalancedC.rank(h:BalancedC a w z q₀ n)(hm:m≤n)(α β:k):
  finrank k (area α β a w z q₀ m)=amount a w z q₀ m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,mark_count] at he
 exact he
end Aster71.DoubleCut
end
end
end DoubleRank
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
/-- The weight of X₀ is one. The other three coordinates each have weight two.
Within degree n the new inequality forces a common factor in the translated forms. -/
def slope(i:Coord):ℕ:=if i=0 then 1 else 2
theorem slope_eq(x:Shape):Finsupp.weight slope x=x.degree+(x 1+x 2+x 3):=by
 rw[Finsupp.weight_eq_sum,deg_eq]
 simp[smul_eq_mul,slope,Fin.sum_univ_succ]
 ring
def offset (L n : ℕ) := 2*n-L
def tiles(a w l q₀ L:ℕ):=(Hinge.pool a w l q₀).filter fun x=>Finsupp.weight slope x≤L
theorem tile:x∈tiles n w l q₀ L↔x.degree≤n∧ord x≤w∧x 3≤l ∧
  x 2+x 3≤q₀∧x.degree+(x 1+x 2+x 3)≤L:=by
 rw[tiles,mem_filter,Hinge.inside,slope_eq]
 tauto
def charge(w l q₀ L m:ℕ)(x:Shape):=
 let i:=offset L x.degree
 Tickets.Joint.fee w l q₀ (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(n w l q₀ L m:ℕ):= ∑x∈tiles n w l q₀ L,charge w l q₀ L m x
def keys(n w l q₀ L m:ℕ):=(tiles n w l q₀ L).sigma (fun x=>range (charge w l q₀ L m x))
theorem keys_card(m:ℕ):(keys n w l q₀ L m).card=bill n w l q₀ L m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(n w l q₀ L m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys n w l q₀ L m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α n w l q₀ L m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α n w l q₀ L m)≤bill n w l q₀ L m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles n w l q₀ L)(hi:i<charge w l q₀ L m x)(α:k):
  col α m x i∈targets α n w l q₀ L m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(htop:a+b+c+d+(b+c+d)≤L):project α m ((unitJet α).raw h a b c d)∈targets α n w l q₀ L m:=by
 let q:=a+b+c+d
 let i:=offset L q
 have hi:i≤a:=by
  unfold i offset q
  omega
 let J:=unitJet α
 let U:=(targets α n w l q₀ L m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α n w l q₀ L m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤q₀ →
   h<Tickets.Joint.fee w l q₀ (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α n w l q₀ L m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':i+a+b+c+d+(b+c+d)≤L:=by
       have hi':i=2*q-L:=rfl
       omega
      have hq:q≤n:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤n by omega,hw,hd,hc,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.Joint.fee w l q₀ (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
    rw[heq,show offset L q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α n w l q₀ L m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α n w l q₀ L m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w l q₀ L m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times (L:=L) α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd hc
  (by omega)
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles n w l q₀ L)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α n w l q₀ L m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def frame(k:Type)[Field k](a w z q₀ L:ℕ):Submodule k (Form k):=
 (restrictSupport (Polynomial k) (↑(tiles a w z q₀ L):Set Shape)).restrictScalars k
theorem member:F∈frame k a w z q₀ L↔ ∀x∈F.support,x∈tiles a w z q₀ L:=
 mem_restrictSupport_iff (Polynomial k)
theorem caps:F∈frame k a w z q₀ L↔F∈DoubleCut.cell k a w z q₀∧WeightCap slope L F:=by
 constructor
 · intro hf
   exact⟨DoubleCut.member.mpr fun x hx=>(mem_filter.mp (member.mp hf x hx)).1,
    fun x hx=>(mem_filter.mp (member.mp hf x hx)).2⟩
 · rintro ⟨hf,hg⟩
   exact member.mpr fun x hx=>mem_filter.mpr ⟨DoubleCut.member.mp hf x hx,hg x hx⟩
theorem stable_cap{g:Form k →ₐ[Polynomial k] Form k}
  (hg:Contact.Stable g)(hF:F∈frame k a w z q₀ L):g F∈frame k a w z q₀ L:=by
 rw[caps] at hF ⊢
 refine⟨DoubleCut.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[slope_eq,deg_eq,slope]
   rw[ord_eq] at hw
   rw[deg_eq] at hd
   split
   · subst i
     change _≤0 at hw
     omega
   omega
theorem product(hF:F∈frame k a w z q₀ L)(hG:G∈frame k b u l r₀ s):
  F*G∈frame k (a+b) (w+u) (z+l) (q₀+r₀) (L+s):=by
 rw[caps] at hF hG ⊢
 exact⟨DoubleCut.product hF.1 hG.1,hF.2.mul hG.2⟩
def area(α β:k)(a w l q₀ L m:ℕ):Submodule k (Image α m):=
 (frame k a w l q₀ L).map (channel α β m)
theorem area_le(α β:k)(a w l q₀ L m:ℕ):
  area α β a w l q₀ L m≤targets α a w l q₀ L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (member.mp hF x hx) _
instance area_finite:Module.Finite k (area α β a w l q₀ L m):=
 Module.Finite.of_injective (Submodule.inclusion (area_le ..))
  (Submodule.inclusion_injective _)
theorem area_bound(α β:k)(a w l q₀ L m:ℕ):
  finrank k (area α β a w l q₀ L m)≤bill a w l q₀ L m:=
 (Submodule.finrank_mono (area_le ..)).trans (targets_bound ..)
end Aster71.Bevel
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem twos(f:ℕ→ℕ)(n:ℕ):
  (∑k∈range n,f k) =
   (∑k∈range ((n+1)/2),f (2*k)) + ∑k∈range (n/2),f (2*k+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih]
  rcases Nat.even_or_odd n with h|h
  · obtain⟨j,h⟩:=h
    rw[show(n+1)/2=j by omega,show n/2=j by omega,show(n+1+1)/2=j+1 by omega,
     sum_range_succ,show 2*j=n by omega,add_right_comm]
  obtain⟨j,h⟩:=h
  rw[show(n+1)/2=j+1 by omega,show n/2=j by omega,show(n+1+1)/2=j+1 by omega,
   sum_range_succ (f:=fun k=>f (2*k+1)),show 2*j+1=n by omega,add_assoc]
def chunk(f:ℕ→ℕ)(n r:ℕ):=
 ∑k∈range ((n+3-r)/4),f (4*k+r)
theorem fours(f:ℕ→ℕ)(n:ℕ):
  (∑k∈range n,f k) =
   (chunk f n 0+chunk f n 2)+(chunk f n 1+chunk f n 3):=by
 rw[twos f n,twos (fun k=>f (2*k)),twos (fun k=>f (2*k+1))]
 simp only[chunk,show((n+1)/2+1)/2=(n+3-0)/4 by omega,
  show((n+1)/2)/2=(n+3-2)/4 by omega,show(n/2+1)/2=(n+3-1)/4 by omega,
  show n/2/2=(n+3-3)/4 by omega]
 simp only[show ∀j:ℕ,2*(2*j)=4*j by intro j;omega,
  show ∀j:ℕ,2*(2*j+1)=4*j+2 by intro j;omega,add_zero,add_assoc]
/-- Sum a quadratic times a quadratic, clearing power sum denominators. -/
def quadraticSum(a b c d e f n:ℤ):=
 60*n*a*d+30*n*(n-1)*(a*e+b*d) +
 10*n*(n-1)*(2*n-1)*(a*f+b*e+c*d) +
 15*n^2*(n-1)^2*(b*f+c*e) +
 2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*c*f
theorem quadratic_sum(a b c d e f:ℤ)(n:ℕ):
  60*(∑k∈range n,(a+b*(k:ℤ)+c*(k:ℤ)^2)*(d+e*(k:ℤ)+f*(k:ℤ)^2)) =
   quadraticSum a b c d e f n:=by
 induction n with
 | zero=>simp[quadraticSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold quadraticSum
  ring
end Aster71.Bevel
end
end
section
set_option autoImplicit false
section BevelRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def liftJet(β:k)(s₀:Scales k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![xx 0-cc (Polynomial.C β),xx 1,cc s₀.A*xx 2,cc s₀.B*xx 3]
theorem lift_stable(β:k)(s₀:Scales k):Contact.Stable (liftJet β s₀):=by
 intro i
 rw[liftJet,aeval_X]
 fin_cases i
 · exact Submodule.sub_mem _ (var_box 0) (const_box _)
 · exact var_box 1
 · exact coeff_box _ (var_box 2)
 · exact coeff_box _ (var_box 3)
theorem lift_form(α β:k)(s₀:Scales k)(x:Shape)(i:ℕ):
  tube α β (liftJet β s₀ (monomial x (localX α^i)))=colForm α x i:=by
 rw[mono_eq]
 simp only[liftJet,map_mul,map_pow,aeval_X,algHom_C,Matrix.cons_val,tube_X,tube_C,
  map_sub,algebraMap_eq,colForm,unitJet,Jet.raw,lineX]
 rw[show cc s₀.A*(-2*xx 1)= -xx 1 by linear_combination -(xx 1)*s₀.two,
   show cc s₀.B*(6*xx 2)=xx 2 by linear_combination (xx 2)*s₀.six]
 ring
theorem area_eq[CharP k 2130706433](α β:k)(a w z q₀ L m:ℕ):
  area α β a w z q₀ L m=targets α a w z q₀ L m:=by
 apply le_antisymm (area_le ..)
 obtain⟨s₀⟩:=scales_exist k
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,_⟩:=mem_sigma.mp j.property
 refine⟨_,stable_cap (lift_stable β s₀) (F:=monomial j.val.1 (localX α^j.val.2)) ?_,
  congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
 exact member.mpr fun y hy=>(mem_singleton.mp (support_monomial_subset hy)).symm ▸ hx
def drop(i:ℕ)(x:Shape):=vec (x 0-i) (x 1) (x 2) (x 3)
theorem drop_ok(hx:x∈tiles a w z q₀ L):offset L x.degree≤x 0:=by
 have h:=(mem_filter.mp hx).2
 rw[slope_eq,deg_eq] at h
 rw[offset,deg_eq]
 omega
theorem drop_inj(hx:i≤x 0)(hy:i≤y 0)(he:drop i x=drop i y):x=y:=by
 have h (j:Coord):=DFunLike.congr_fun he j
 have h₀:x 0-i=y 0-i:=h 0
 ext j
 fin_cases j
 · change x 0=y 0
   omega
 · exact h 1
 · exact h 2
 · exact h 3
theorem drop_form(α:k)(j:ℕ)(hx:i≤x 0):
  colForm α x j=lead α^i*colForm α (drop i x) j:=by
 change (unitJet α).raw j (x 0) (x 1) (x 2) (x 3) =
  lead α^i*(unitJet α).raw j (x 0-i) (x 1) (x 2) (x 3)
 simp only[Jet.raw,unitJet]
 conv=>lhs;rw[←Nat.add_sub_of_le hx,pow_add]
 ring
theorem lead_cancel(h:lineX α^m∣lead α^i*F):lineX α^(m-i)∣F:=by
 let U:=xx 0+lineX α*xx 1+lineX α^2*xx 2+lineX α^3*xx 3
 have eu:lead α=lineX α*U:=by unfold U lead;ring
 have hn:¬lineX α∣U:=by
  intro hd
  have h₀:lineX α∣xx 0:=by
   have he:U=xx 0+lineX α*(xx 1+lineX α*xx 2+lineX α^2*xx 3):=by
    unfold U;ring
   rw[he] at hd
   exact(dvd_add_left (dvd_mul_right _ _)).mp hd
  have ht:=map_dvd (MvPolynomial.eval (fun _:Coord=>(1:Polynomial k))) h₀
  rw[lineX,MvPolynomial.eval_C,MvPolynomial.eval_X] at ht
  exact(Polynomial.prime_X_sub_C α).not_isUnit (isUnit_of_dvd_one ht)
 rw[eu,mul_pow,mul_assoc] at h
 exact(line_prime α).pow_dvd_of_dvd_mul_left _ (fun hh=>hn ((line_prime α).dvd_of_dvd_pow hh))
  (cancel_line h)
end Aster71.Bevel
end
end
end BevelRank
section BevelFree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Idx(a w z q₀ L m:ℕ):= ↥(keys a w z q₀ L m)
def layer(a w z q₀ L m q:ℕ):=Finset.univ.filter fun j:Idx a w z q₀ L m=>
 q=j.val.1.degree
theorem degree_at(j: ↥(layer a w z q₀ L m q)):q=j.val.val.1.degree:=
 (mem_filter.mp j.property).2
theorem enough(j: ↥(layer a w z q₀ L m q)):offset L q≤j.val.val.1 0:=by
 rw[congrArg (offset L) (degree_at j)]
 exact drop_ok (mem_sigma.mp j.val.property).1
def smaller(j: ↥(layer a w z q₀ L m q)):
  ↥(DoubleCut.marks a w z q₀ (m-offset L q)):=
 ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.val.property
  obtain⟨ha,hw,hd,hc,_⟩:=tile.mp hx
  refine mem_sigma.mpr ⟨Hinge.inside.mpr ⟨?_,?_,hd,hc⟩,?_⟩
  · rw[deg_eq] at ha ⊢
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
  · rw[ord_eq] at hw ⊢
    exact hw
  rw[congrArg (offset L) (degree_at j)]
  exact hi⟩
theorem smaller_inj:Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (L:=L) (m:=m) (q:=q)):=by
 intro i j he
 have hx:=drop_inj (enough i) (enough j) (congrArg (fun u=>u.val.1) he)
 have ht:i.val.val.2=j.val.val.2:=congrArg (fun u=>u.val.2) he
 exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))
theorem cut_rows{ι:Type} [Fintype ι](f:ι→Form k)(d:ι→ℕ)(c:ι→k)
  (hf:∀j,IsHomogeneous (f j) (d j))(hr:lineX α^m∣ ∑j,c j•f j)(q:ℕ):
  lineX α^m∣ ∑j: ↥(univ.filter (fun j=>q=d j)),c j.val•f j.val:=by
 let B:=(homogeneousComponent (σ:=Coord) (R:=Polynomial k) q).restrictScalars k
 have he:lineX α^m∣B (∑j,c j•f j):=by
  rw[line_coeff] at hr ⊢
  intro x
  rw[LinearMap.restrictScalars_apply,coeff_homogeneousComponent]
  split
  · exact hr x
  exact dvd_zero _
 rw[map_sum] at he
 rw[sum_coe_sort _ (fun j=>c j•f j),sum_filter]
 refine Eq.mp (congrArg (fun v=>lineX α^m∣v) (sum_congr rfl ?_)) he
 intro i _
 rw[map_smul,LinearMap.restrictScalars_apply,homogeneousComponent_of_mem (hf i)]
 split<;>simp
variable[CharP k 2130706433]
theorem independent(h:DoubleCut.BalancedC a w z q₀ n)(hm:m≤n)(α:k)(L:ℕ):
  LinearIndependent k (fun j:Idx a w z q₀ L m=>col α m j.val.1 j.val.2):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc j
 let f (i:Idx a w z q₀ L m):=colForm α i.val.1 i.val.2
 let d (i:Idx a w z q₀ L m):=i.val.1.degree
 have hf (i):IsHomogeneous (f i) (d i):=by
  rw[show d i=_ from deg_eq i.val.1]
  exact raw_hom ..
 let q:=d j
 let I:=layer a w z q₀ L m q
 let v (i: ↥I):=colForm α (smaller i).val.1 (smaller i).val.2
 let b (i: ↥I):=c i.val
 have hs:lineX α^m∣ ∑i: ↥I,b i•f i.val:=
  cut_rows f d c hf ((project_rows α m c f).mp hc) q
 have hh (i: ↥I):f i.val=lead α^offset L q*v i:=drop_form α _ (enough i)
 simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
 have h₀:lineX α^(m-offset L q)∣ ∑i,b i•v i:=lead_cancel hs
 have hl:LinearIndependent k (fun i: ↥I=>
   DoubleCut.columnListC α a w z q₀ (m-offset L q) (smaller i)):=
  (h.independent ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
 exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
  ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
theorem rank(h:DoubleCut.BalancedC a w z q₀ n)(hm:m≤n)(α β:k)(L:ℕ):
  finrank k (area α β a w z q₀ L m)=bill a w z q₀ L m:=by
 rw[area_eq]
 have he:=finrank_span_eq_card (independent h hm α L)
 rw[Fintype.card_coe,keys_card] at he
 exact he
end Aster71.Bevel
end
end
end BevelFree
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ A:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure Fit(a w z p Y₀:ℕ):Prop where
 tall:3*w≤2*a
 narrow:2*Y₀≤w
 third:Y₀≤2*z
 pair:Y₀≤p
structure Fits(a w z p Y₀ m:ℕ):Prop extends Fit a w z p Y₀ where
 first:m+Y₀≤a
 second:m+w+3*Y₀≤a+4*p
 last:m+w+Y₀≤a+2*(z+p)
abbrev Quad:=Σ _i:ℕ,Σ _j:ℕ,Σ _d:ℕ,ℕ
/-- Consecutive shelves near the top, indexed by degree gap, excess derivative
index, final exponent and spare derivative index. -/
@[irreducible] def board (w Y₀:ℕ):Finset Quad:=
 (range Y₀).sigma fun i=>(range (Y₀-i)).sigma fun j=>
  (range (j/2+1)).sigma fun d=>range (w+d-2*j+1)
def point(a w i j d s:ℕ):Shape:=
 vec (a-w-i+s+j) (w+d-2*j-s) (j-2*d) d
def display(a w:ℕ)(v:Quad):=point a w v.1 v.2.1 v.2.2.1 v.2.2.2
def readOff(a w:ℕ)(x:Shape):Quad:=
 ⟨a-x.degree,x 2+2*x 3,x 3,w-ord x⟩
theorem board_iff:⟨i,j,d,s⟩∈board w Y₀↔
  i<Y₀∧j<Y₀-i∧d<j/2+1∧s<w+d-2*j+1:=by
 unfold board
 simp only[mem_sigma,mem_range]
theorem info(h:Fit a w z p Y₀)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  (point a w i j d s).degree=a-i∧ord (point a w i j d s)=w-s ∧
  point a w i j d s 1+point a w i j d s 2+point a w i j d s 3=w-s-j:=by
 have ha:=h.tall
 have hw:=h.narrow
 rw[deg_eq,ord_eq]
 change a-w-i+s+j+(w+d-2*j-s)+(j-2*d)+d=a-i ∧
  w+d-2*j-s+2*(j-2*d)+3*d=w-s∧w+d-2*j-s+(j-2*d)+d=w-s-j
 omega
theorem read_display(h:Fit a w z p Y₀){v:Quad}(hv:v∈board w Y₀):
  readOff a w (display a w v)=v:=by
 rcases v with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=board_iff.mp hv
 obtain⟨ha,hw,_⟩:=info h hi hj hd hs
 have h₁:=h.tall
 have h₂:=h.narrow
 change readOff a w (point a w i j d s)=_
 rw[readOff,ha,hw]
 change (⟨a-(a-i),j-2*d+2*d,d,w-(w-s)⟩:Quad)=_
 rw[show a-(a-i)=i by omega,show j-2*d+2*d=j by omega,show w-(w-s)=s by omega]
theorem display_inj(h:Fit a w z p Y₀):Set.InjOn (display a w) (↑(board w Y₀)):=by
 intro i hi j hj he
 exact(read_display h hi).symm.trans ((congrArg _ he).trans (read_display h hj))
theorem board_inside(h:Fit a w z p Y₀):
  (board w Y₀).image (display a w)⊆Hinge.pool a w z p:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hv,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=board_iff.mp hv
 obtain⟨ha,hw,_⟩:=info h hi hj hd hs
 refine Hinge.inside.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_,?_⟩
 · change d≤z
   have:=h.third
   omega
 · change j-2*d+d≤p
   have:=h.pair
   omega
theorem covered(h:Fit a w z p Y₀)(hx:x∈Hinge.pool a w z p)
  (hh:a-x.degree+(x 2+2*x 3)<Y₀):x∈(board w Y₀).image (display a w):=by
 obtain⟨ha,hw,_⟩:=Hinge.inside.mp hx
 have h₁:=h.tall
 have h₂:=h.narrow
 rw[ord_eq] at hw
 refine mem_image.mpr ⟨readOff a w x,?_,?_⟩
 · rw[readOff,board_iff,ord_eq]
   omega
 simp only[readOff,display,point]
 rw[deg_eq,ord_eq]
 rw[deg_eq] at ha hh
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext t
  fin_cases t<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem kept_iff(h:Fit a w z p Y₀)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  point a w i j d s∈tiles a w z p (a+w-Y₀)↔Y₀-i-j≤ s:=by
 have hv:point a w i j d s∈Hinge.pool a w z p:=
  board_inside h (mem_image.mpr ⟨⟨i,j,d,s⟩,board_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 obtain⟨h₁,h₂,h₃⟩:=info h hi hj hd hs
 rw[tiles,mem_filter,and_iff_right hv,slope_eq,h₁,h₃]
 have:=h.tall
 have:=h.narrow
 omega
end Aster71.Bevel
end
end
section
set_option autoImplicit false
section BevelRow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- On the upper corner, either the third derivative capacity or the remaining
ordinary degree determines the last usable row. -/
def edge(s e:ℕ):=min (3*s) (2*s+e)
theorem edge_bound{A B C D T U P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T≤A)(hT:T≤ s)
  (hw:U+s+2*J≤W)
  (hp:U+s+4*J≤4*P)
  (hz:U+s+2*J≤2*(Z₀+P))
  (h₁:U≤3*T)(h₂:U≤2*T+(Z₀-D)):
  U≤Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)):=by
 have he:U≤2*T+(P-(C+D)):=by omega
 have hf:2*(U-T)≤U+s:=by omega
 have h₃:U≤T+(P-(C+D))+min (Z₀-D) (P-(C+D)):=by omega
 have h₄:U≤ s+B:=by omega
 have h₅:4*U≤6*s+3*B:=by omega
 have h₆:3*U≤4*s+2*B:=by omega
 unfold Tickets.pairedGain Tickets.gain Tickets.limit
 dsimp only
 repeat' first | apply le_min | rw[Nat.le_div_iff_mul_le (by decide)]
 all_goals omega
theorem edge_exact{A B C D T P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T=min A s)
  (hw:m≤W∧(0< m→m+s+2*J≤W))
  (hp:0< m→m+s+4*J≤4*P)
  (hz:0< m→m+s+2*J≤2*(Z₀+P)):
  m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))=m-edge T (Z₀-D):=by
 rcases Nat.eq_zero_or_pos m with he|he
 · simp[he]
 let U:=min m (edge T (Z₀-D))
 have h₁:U≤ m:=min_le_left ..
 have h₂:U≤3*T:=(min_le_right ..).trans (min_le_left ..)
 have h₃:U≤2*T+(Z₀-D):=(min_le_right ..).trans (min_le_right ..)
 have h₄:=edge_bound (U:=U) (A:=A) (P:=P) (Z₀:=Z₀) hJ hS
  (le_trans hA.le (min_le_left ..)) (le_trans hA.le (min_le_right ..))
  (by have:=hw.2 he;omega) (by have:=hp he;omega) (by have:=hz he;omega) h₂ h₃
 have h₅:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤edge T (Z₀-D):=by
  let e:=min (Z₀-D) (P-(C+D))
  have he:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤Tickets.gain A B C s e:=min_le_left ..
  have ht:Tickets.gain A B C s e≤edge T e:=by
   rw[hA]
   rcases le_total A s with h|h
   · rw[min_eq_left h]
     exact min_le_left ..
   rw[min_eq_right h]
   exact(min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine(he.trans ht).trans ?_
  exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
 unfold U at h₄
 omega
end Aster71.Bevel
end
end
end BevelRow
section BevelPoint
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
def paid(a w z p Y₀ m:ℕ)(x:Shape):=
 if x∈tiles a w z p (a+w-Y₀) then charge w z p (a+w-Y₀) m x else 0
theorem gain_tall(ha:s≤a):
  Tickets.pairedGain a b c s e f=Tickets.pairedGain s b c s e f:=by
 unfold Tickets.pairedGain Tickets.gain
 dsimp only
 have he:Tickets.limit b c s (min e f)≤ min (3*s) (2*s+min e f):=
  le_trans (min_le_left ..) (min_le_left ..)
 generalize Tickets.limit b c s (min e f)=t at *
 rw[min_eq_right (show t≤ min (3*a) (2*a+min e f) by omega),min_eq_right he,
  min_eq_right (show s+f+min e f≤a+f+min e f by omega),min_self]
theorem off_board(h:Fit a w z p Y₀)(hx:x∈Hinge.pool a w z p)
  (hn:x∉(board w Y₀).image (display a w)):
  Hinge.charge w z p m x=paid a w z p Y₀ m x:=by
 have he:Y₀≤a-x.degree+(x 2+2*x 3):=le_of_not_gt (fun hh=>hn (covered h hx hh))
 obtain⟨ha,hw,_⟩:=Hinge.inside.mp hx
 have h₁:=h.tall
 have h₂:=h.narrow
 have hh:=deg_eq x
 rw[ord_eq] at hw
 have ht:x∈tiles a w z p (a+w-Y₀):=by
  rw[tiles,mem_filter,slope_eq]
  exact⟨hx,by omega⟩
 by_cases ho:offset (a+w-Y₀) x.degree=0
 · simp only[paid,if_pos ht,charge,Hinge.charge,ho,Nat.sub_zero]
 unfold offset at ho
 let t:=offset (a+w-Y₀) x.degree
 let v:=w-(x 1+2*x 2+3*x 3)
 have hv:v≤x 0-t:=by unfold v t offset;omega
 rw[paid,if_pos ht,Hinge.charge,charge]
 dsimp only[Tickets.Joint.fee,Tickets.Joint.saved]
 rw[gain_tall (show v≤x 0 by omega),gain_tall hv]
 generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3))=g
 have ha':t≤x 0:=by unfold t offset;omega
 change m-(x 0+_)=m-t-(x 0-t+_)
 omega
def ridge(e s:ℕ):=s+edge s e
def height(a w i j m:ℕ):=m+w+i-(a+j)
theorem on_row(h:Fits a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1)
  (ht:t≤a-w-i+s+j)
  (ht':min (a-w-i+s+j-t) s=q):
  Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
   height a w i j m-(s+edge q (z-d)):=by
 have ha:=h.tall
 have hw:=h.narrow
 have h₀:=h.first
 have h₁:=h.second
 have h₂:=h.last
 have hm:w+d-2*j-s+2*(j-2*d)+3*d+s=w:=by omega
 have hs':w-(w+d-2*j-s+2*(j-2*d)+3*d)=s:=by omega
 rw[Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
 rw[edge_exact (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
  (by omega) (by omega) (by omega)]
 unfold height
 omega
theorem release_eq(h:Fits a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  Hinge.charge w z p m (point a w i j d s)=height a w i j m-ridge (z-d) s:=by
 have hh:=on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
 simp only[Nat.sub_zero] at hh
 exact hh
theorem take_eq(h:Fits a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  paid a w z p Y₀ m (point a w i j d s) =
   if Y₀-i-j≤ s then height a w i j m-((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0:=by
 have ha:=h.tall
 have hw:=h.narrow
 simp only[paid,kept_iff h.toFit hi hj hd hs]
 split
 next hv=>
  have hdg:=(info h.toFit hi hj hd hs).1
  let r:=offset (a+w-Y₀) (a-i)
  have hr:a-w-i+s+j-r=s-(Y₀-i-j):=by unfold r offset;omega
  rw[charge,hdg]
  have hh:=on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
   (by omega)
  unfold ridge
  rw[←add_assoc,Nat.add_sub_of_le hv]
  exact hh
 rfl
end Aster71.Bevel
end
end
end BevelPoint
end
section
set_option autoImplicit false
section BevelCount
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def ceil4(x:ℕ):=(x+3)/4
def na1U(x:ℕ):=(x+2)/3-(x+3)/4
def level(e s:ℕ):=s+min (3*s) (2*s+e)
def rowGain(e h q:ℕ):=
 ∑r∈range q,(ceil4 (h-r)+na1U (h-r-4*e))
theorem less_level(e s h:ℕ):
  level e s<h↔s<ceil4 h+na1U (h-4*e):=by
 unfold level ceil4 na1U
 omega
theorem below_count(hn:h≤n)(e:ℕ):
  (∑s∈range n,if level e s<h then 1 else 0) =
   ceil4 h+na1U (h-4*e):=by
 have he:(range n).filter (fun s=>level e s<h) =
   range (ceil4 h+na1U (h-4*e)):=by
  ext s
  rw[mem_filter,mem_range,mem_range,←less_level]
  unfold level
  omega
 rw[←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
def spent(e q h s:ℕ):=if q≤ s then h-(q+level e (s-q)) else 0
theorem shifted(hn:h≤n)(hq:q≤n)(e:ℕ):
  (∑s∈range n,spent e q h s)= ∑s∈range n,(h-q-level e s):=by
 conv_lhs=>rw[show n=q+(n-q) by omega,sum_range_add]
 have hz:(∑s∈range q,spent e q h s)=0:=by
  refine sum_eq_zero fun s hs=> ?_
  rw[spent,if_neg (not_le.mpr (mem_range.mp hs))]
 rw[hz,zero_add]
 trans ∑s∈range (n-q),(h-q-level e s)
 · refine sum_congr rfl fun s _=> ?_
   rw[spent,if_pos (by omega),show q+s-q=s by omega,Nat.sub_sub]
 refine sum_subset (range_mono (Nat.sub_le n q)) fun s hs ht=> ?_
 rw[mem_range] at ht
 unfold level
 omega
theorem row_split(hn:h≤n)(hq:q≤n)(e:ℕ):
  (∑s∈range n,(h-level e s)) =
   (∑s∈range n,spent e q h s)+rowGain e h q:=by
 have hh (s:ℕ):h-level e s=h-q-level e s +
   ∑r∈range q,if level e s<h-r then 1 else 0:=by
  have he:(range q).filter (fun r=>level e s<h-r)=range (min q (h-level e s)):=by
   ext r
   rw[mem_filter,mem_range,mem_range]
   omega
  rw[←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
  omega
 rw[shifted hn hq]
 refine(sum_congr rfl (fun s _=>hh s)).trans ?_
 rw[sum_add_distrib,sum_comm (s:=range n) (t:=range q)]
 congr 1
 refine sum_congr rfl fun r _=>below_count (by omega) e
end Aster71.Bevel
end
end
end BevelCount
section BevelDrop
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
def savings(a w z Y₀ m:ℕ):=
 ∑i∈range Y₀, ∑j∈range (Y₀-i), ∑d∈range (j/2+1),
  rowGain (z-d) (height a w i j m) (Y₀-i-j)
theorem point_sum(h:Fits a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1):
  (∑s∈range (w+d-2*j+1),Hinge.charge w z p m (point a w i j d s)) =
   (∑s∈range (w+d-2*j+1),paid a w z p Y₀ m (point a w i j d s)) +
    rowGain (z-d) (height a w i j m) (Y₀-i-j):=by
 have hh:=h.first
 have hw:=h.narrow
 have he:=row_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
  (by unfold height;omega) (by omega) (z-d)
 refine(sum_congr rfl fun s hs=>release_eq h hi hj hd (mem_range.mp hs)).trans
  (he.trans (congrArg (fun n=>n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
 exact sum_congr rfl fun s hs=>(take_eq h hi hj hd (mem_range.mp hs)).symm
theorem displayed(h:Fits a w z p Y₀ m):
  (∑x∈(board w Y₀).image (display a w),Hinge.charge w z p m x) =
   (∑x∈(board w Y₀).image (display a w),paid a w z p Y₀ m x) +
   savings a w z Y₀ m:=by
 rw[sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
 unfold board savings
 simp only[sum_sigma,display]
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 rw[←sum_add_distrib]
 exact sum_congr rfl fun d hd=>point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)
/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum(h:Fits a w z p Y₀ m):
  (∑x∈Hinge.pool a w z p,Hinge.charge w z p m x) =
   bill a w z p (a+w-Y₀) m+savings a w z Y₀ m:=by
 have hs:tiles a w z p (a+w-Y₀)⊆Hinge.pool a w z p:=by
  rw[tiles];exact filter_subset _ _
 have hp: ∑x∈Hinge.pool a w z p,paid a w z p Y₀ m x=bill a w z p (a+w-Y₀) m:=by
  rw[←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx=>by rw[paid,if_neg hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,if_pos hx]
 have hv:=board_inside h.toFit
 rw[←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
 exact congrArg (fun n=>n+_) (sum_congr rfl fun x hx=>off_board h.toFit
  (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
end Aster71.Bevel
end
end
end BevelDrop
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ Y₁ X₀ X₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def baseLine(a w Y₀ m:ℕ):= ∑i∈range Y₀, ∑j∈range (Y₀-i),
 (j/2+1) * ∑r∈range (Y₀-i-j),ceil4 (height a w i j m-r)
def pocket(Y₀:ℕ):Finset Quad:=(range Y₀).sigma fun i=>
 (range (Y₀-i)).sigma fun j=>(range (j/2+1)).sigma fun _=>range (Y₀-i-j)
def corner(a w z m:ℕ)(v:Quad):=
 height a w v.1 v.2.1 m-v.2.2.2-4*(z-v.2.2.1)
def surplus(a w z Y₀ m:ℕ):=
 ∑v∈pocket Y₀,na1U (corner a w z m v)
theorem split_gain(a w z Y₀ m:ℕ):
  savings a w z Y₀ m=baseLine a w Y₀ m+surplus a w z Y₀ m:=by
 unfold savings baseLine surplus rowGain pocket
 simp only[sum_sigma,corner,sum_add_distrib,sum_const,card_range,smul_eq_mul]
theorem mem_pocket:⟨i,j,d,r⟩∈pocket Y₀↔
  i<Y₀∧j<Y₀-i∧d<j/2+1∧r<Y₀-i-j:=by
 simp only[pocket,mem_sigma,mem_range]
theorem pocket_mono(h:Y₀≤Y₁):pocket Y₀⊆pocket Y₁:=by
 rintro ⟨i,j,d,r⟩ hv
 rw[mem_pocket] at hv ⊢
 omega
def triangle(n:ℕ):=(range n).sigma fun i=>range (n-i)
theorem triangle_card(n:ℕ):(triangle n).card=n*(n+1)/2:=by
 have he (n:ℕ):2*(∑i∈range n,(n-i))=n*(n+1):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have hh: ∑i∈range n,(n+1-i)= ∑i∈range n,(n-i+1):=
    sum_congr rfl fun i hi=>by have:=mem_range.mp hi;omega
   rw[sum_range_succ,hh,sum_add_distrib,sum_const,card_range,smul_eq_mul]
   rw[show n+1-n=1 by omega]
   linarith only[ih]
 simp only[triangle,card_sigma,card_range]
 have:=he n
 omega
def activeCorner(a w z Y₀ m:ℕ):=
 (pocket Y₀).filter fun v=>0<corner a w z m v
def stamp(Y₀:ℕ)(v:Quad):(Σ _:ℕ,ℕ)×ℕ×ℕ:=
 (⟨v.2.1-2*v.2.2.1,v.2.2.2⟩,Y₀-v.1-v.2.1,v.2.2.1)
theorem stamp_inj(Y₀:ℕ):Set.InjOn (stamp Y₀) (↑(pocket Y₀)):=by
 rintro ⟨i,j,d,r⟩ h₁ ⟨i',j',d',r'⟩ h₂ he
 have hs:=mem_pocket.mp h₁
 have ht:=mem_pocket.mp h₂
 have hd:=congrArg (fun z=>z.2.2) he
 have hj:=congrArg (fun z=>z.1.1) he
 have hi:=congrArg (fun z=>z.2.1) he
 have hr:=congrArg (fun z=>z.1.2) he
 simp only[stamp] at hd hj hi hr
 rw[show i=i' by omega,show j=j' by omega,show d=d' by omega,show r=r' by omega]
theorem active_bound(hZ:m+w+Y₀≤a+4*z+X₀):
  (activeCorner a w z Y₀ m).card ≤
   ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1)):=by
 have hh:(activeCorner a w z Y₀ m).image (stamp Y₀) ⊆
   triangle (X₀/2+1) ×ˢ (range (X₀+1) ×ˢ range (Y₀/2+1)):=by
  intro x hx
  obtain⟨⟨i,j,d,r⟩,hv,rfl⟩:=mem_image.mp hx
  obtain⟨hg,he⟩:=mem_filter.mp hv
  have ht:=mem_pocket.mp hg
  simp only[corner,height] at he
  simp only[stamp,mem_product,triangle,mem_sigma,mem_range]
  omega
 have h₁:=card_le_card hh
 rw[card_image_of_injOn ((stamp_inj Y₀).mono (show(↑(activeCorner a w z Y₀ m):Set Quad)
  ⊆ ↑(pocket Y₀) from fun v hv=>(mem_filter.mp hv).1)),card_product,card_product,
  card_range,card_range,triangle_card] at h₁
 exact h₁
end Aster71.Bevel
end
end
section
set_option autoImplicit false
section BevelLine
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ Y₁ X₀ X₁:ℕ}
def weightRow(n:ℕ):=(n/2+1)*((n+1)/2+1)
def pen(n:ℕ):=(n/4+1)*(n-2*(n/4))
theorem sum_weightRow(n:ℕ): ∑j∈range (n+1),(j/2+1)=weightRow n:=by
 induction n with
 | zero=>decide
 | succ n ih=>
  rw[sum_range_succ,ih,weightRow,weightRow]
  rw[show(n+1+1)/2=n/2+1 by omega]
  ring
theorem pen_next(n:ℕ):pen (n+1)=pen n+ceil4 (n+1):=by
 unfold pen ceil4
 rw[show(n+1+3)/4=n/4+1 by omega]
 by_cases he:(n+1)/4=n/4
 · rw[he,show n+1-2*(n/4)=n-2*(n/4)+1 by omega]
   ring
 rw[show(n+1)/4=n/4+1 by omega,show n+1-2*(n/4+1)=2*(n/4)+2 by omega,
  show n-2*(n/4)=2*(n/4)+3 by omega]
 ring
theorem add_pen(m a n:ℕ):
  (∑i∈range n,ceil4 (m+i-a))+pen (m-(a+1))=pen (m+n-(a+1)):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_right_comm,ih]
  by_cases h:m+n≤a
  · rw[show m+n-(a+1)=0 by omega,show m+n-a=0 by omega,show m+(n+1)-(a+1)=0 by omega]
    decide
  rw[show m+(n+1)-(a+1)=(m+n-(a+1))+1 by omega,pen_next,
   show m+n-(a+1)+1=m+n-a by omega]
theorem collapse(f:ℕ→ℕ)(n:ℕ):
  (∑j∈range n,(j/2+1)*∑r∈range (n-j),f (j+r)) =
   ∑k∈range n,weightRow k*f k:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have he (j:ℕ) (hj:j∈range n):
    (j/2+1)*∑r∈range (n+1-j),f (j+r) =
    (j/2+1)*∑r∈range (n-j),f (j+r)+(j/2+1)*f n:=by
   have:=mem_range.mp hj
   rw[show n+1-j=n-j+1 by omega,sum_range_succ,show j+(n-j)=n by omega,mul_add]
  rw[sum_range_succ,sum_range_succ,sum_congr rfl he,sum_add_distrib,ih,
   ←sum_mul,show n+1-n=1 by omega,sum_range_one,add_zero,add_assoc,
   ←add_mul,←sum_range_succ (f:=fun j=>j/2+1),sum_weightRow]
theorem swap_tri(f:ℕ→ℕ→ℕ)(n:ℕ):
  (∑i∈range n,∑j∈range (n-i),f i j) =
   ∑j∈range n,∑i∈range (n-j),f i j:=by
 have he (i:ℕ):(range n).filter (fun j=>i+j<n)=range (n-i):=by
  ext j
  rw[mem_filter,mem_range,mem_range]
  omega
 trans ∑i∈range n,∑j∈range n,if i+j<n then f i j else 0
 · refine sum_congr rfl fun i _=> ?_
   rw[←sum_filter,he]
 rw[sum_comm]
 refine sum_congr rfl fun j _=> ?_
 simp_rw [add_comm _ j]
 rw[←sum_filter,he]
def spanCharge(Y₀ v x:ℕ):= ∑j∈range Y₀,weightRow j*pen (x-v*j)
theorem line_eq(a w Y₀ m:ℕ):
  baseLine a w Y₀ m+spanCharge Y₀ 1 (m+w-(a+1)) =
   spanCharge Y₀ 2 (m+w+Y₀-(a+1)):=by
 let f:=fun i k=>ceil4 (m+w+i-(a+k))
 have hx (i:ℕ):(∑j∈range (Y₀-i),(j/2+1)*
   ∑r∈range (Y₀-i-j),ceil4 (height a w i j m-r)) =
   ∑k∈range (Y₀-i),weightRow k*f i k:=by
  rw[←collapse]
  refine sum_congr rfl fun j _=>congrArg ((j/2+1)*·) (sum_congr rfl fun r _=> ?_)
  unfold f height
  rw[Nat.sub_sub,add_assoc a]
 unfold baseLine spanCharge
 rw[sum_congr rfl (fun i _=>hx i),swap_tri (fun i k=>weightRow k*f i k),←sum_add_distrib]
 refine sum_congr rfl fun k hk=> ?_
 have he:=mem_range.mp hk
 rw[←mul_sum,←mul_add]
 refine congrArg (weightRow k*·) ?_
 dsimp only[f]
 rw[show m+w-(a+1)-1*k=m+w-(a+k+1) by omega,add_pen,
  show m+w+(Y₀-k)-(a+k+1)=m+w+Y₀-(a+1)-2*k by omega]
end Aster71.Bevel
end
end
end BevelLine
section BevelLoss
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
def sumRows(a w Y₀:ℕ)(f:ℕ→ℕ→ℕ):=
 ∑k∈range Y₀,weightRow k * ∑i∈range (Y₀-k),f (a-i) (w-k)
def missed(f:ℕ→ℕ→ℕ)(a w z p Y₀:ℕ)(x:Shape):=
 if x∈tiles a w z p (a+w-Y₀) then 0 else f x.degree (x 1+x 2+x 3)
theorem missed_sum(h:Fit a w z p Y₀)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(f:ℕ→ℕ→ℕ):
  (∑s∈range (w+d-2*j+1),missed f a w z p Y₀ (point a w i j d s)) =
   ∑s∈range (Y₀-i-j),f (a-i) (w-(j+s)):=by
 have:=h.narrow
 rw[←sum_subset (range_mono (show Y₀-i-j≤w+d-2*j+1 by omega))
  (f:=fun s=>missed f a w z p Y₀ (point a w i j d s)) (by
   intro s hs hn
   rw[mem_range] at hn hs
   rw[missed,if_pos ((kept_iff h hi hj hd hs).mpr (by omega))])]
 refine sum_congr rfl fun s hs=> ?_
 rw[mem_range] at hs
 have hx:s<w+d-2*j+1:=by omega
 obtain⟨hn,_,hg⟩:=info h hi hj hd hx
 rw[missed,if_neg (mt (kept_iff h hi hj hd hx).mp (not_le.mpr hs)),hn,hg,
  show w-s-j=w-(j+s) by omega]
theorem missed_board(h:Fit a w z p Y₀)(f:ℕ→ℕ→ℕ):
  (∑x∈(board w Y₀).image (display a w),missed f a w z p Y₀ x) =
   sumRows a w Y₀ f:=by
 rw[sum_image (display_inj h)]
 unfold board sumRows
 simp only[sum_sigma,display,mul_sum]
 rw[swap_tri (fun k i=>weightRow k*f (a-i) (w-k))]
 refine sum_congr rfl fun i hi=> ?_
 rw[←collapse (fun k=>f (a-i) (w-k))]
 refine sum_congr rfl fun j hj=> ?_
 rw[sum_congr rfl (fun d hd=>missed_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) f)]
 simp[sum_const]
theorem loss_eq(h:Fit a w z p Y₀)(f:ℕ→ℕ→ℕ):
  (∑x∈Hinge.pool a w z p,f x.degree (x 1+x 2+x 3)) =
   (∑x∈tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3))+sumRows a w Y₀ f:=by
 have hs:tiles a w z p (a+w-Y₀)⊆Hinge.pool a w z p:=filter_subset _ _
 have hm: ∑x∈Hinge.pool a w z p,missed f a w z p Y₀ x =
   ∑x∈Hinge.pool a w z p \ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3):=by
  rw[←sum_sdiff hs (f:=missed f a w z p Y₀),sum_eq_zero (s:=tiles a w z p (a+w-Y₀))
   (f:=missed f a w z p Y₀) (fun x hx=>by rw[missed,if_pos hx]),add_zero]
  exact sum_congr rfl fun x hx=>by rw[missed,if_neg (mem_sdiff.mp hx).2]
 rw[←sum_sdiff hs,←hm,add_comm,←missed_board h]
 congr 1
 symm
 apply sum_subset (board_inside h)
 intro x hx hn
 have he:Y₀≤a-x.degree+(x 2+2*x 3):=le_of_not_gt (fun hh=>hn (covered h hx hh))
 obtain⟨ha,hw,_⟩:=Hinge.inside.mp hx
 have h₁:=h.tall
 have h₂:=h.narrow
 have hh:=deg_eq x
 rw[ord_eq] at hw
 rw[missed,if_pos (show x∈tiles a w z p (a+w-Y₀) from by
  rw[tiles,mem_filter,slope_eq];exact⟨hx,by omega⟩)]
end Aster71.Bevel
end
end
end BevelLoss
end
section
set_option autoImplicit false
section BevelShadow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def shadowC(H:Form k)(α β:k)(a w z q₀ L₀ m:ℕ):Submodule k (Image α m):=
 (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC(H:Form k)(α β:k)(a w z q₀ L₀ m:ℕ):=
 (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)
theorem shadow_leC(hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)(hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀):
  shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m≤area α β a w z q₀ L₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg
theorem modTest_zeroC:modTestC H α β a w z q₀ L₀ m F=0↔
  ∃G∈frame k a w z q₀ L₀,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dimC(hp:Precision α β H j)(a w z q₀ L₀ m:ℕ):
  finrank k (shadowC H α β a w z q₀ L₀ m)=finrank k (area α β a w z q₀ L₀ (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_boundC[CharP k 2130706433](hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)
  (hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀)(hp:Precision α β H j)(hB:DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤frame k a w z q₀ L₀):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m))+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
   ≤ bill a w z q₀ L₀ m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
 have hl:V≤(frame k a w z q₀ L₀).map f:=shadow_leC hb ha hw hz hr hL
 have h₁:Module.Finite k ((frame k a w z q₀ L₀).map f):=area_finite
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
  (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
 have h₂:Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (area_bound ..)
end Aster71.Bevel
end
end
end BevelShadow
section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def volume(a w z q₀ L₀ d n:ℕ):=
 ∑x∈tiles a w z q₀ L₀,(n-d*x.degree)
def stock(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):=
 seriesSpace k (tiles a w l q₀ L₀) (fun x=>n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ L₀ d n):=space_finite
theorem stock_dim(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):
  finrank k (stock k a w l q₀ L₀ d n)=volume a w l q₀ L₀ d n:=series_dim ..
theorem stock_mem:F∈stock k a w l q₀ L₀ d n↔
  ∀x∈F.support,x∈tiles a w l q₀ L₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[stock,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem stock_le:stock k a w l q₀ L₀ d n≤frame k a w l q₀ L₀:=
 fun _ hF=>member.mpr fun x hx=>(stock_mem.mp hF x hx).1
theorem stock_iff(hn:0<n):
  F∈stock k a w z q₀ L₀ d n↔F∈frame k a w z q₀ L₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨stock_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(stock_mem.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure MeterC(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
 localFee:∀j≤b+u, ∃U,L₀≤U ∧
  bill a w z q₀ U (m-e*j)≤δ+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)
variable{δ:ℕ}
theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  ∃B,finrank k ((stock k a w z q₀ L₀ d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 obtain⟨U,hu,hl⟩:=h.localFee j (contact_bound hH hp.divides)
 have he:stock k a w z q₀ L₀ d n≤frame k a w z q₀ U:=by
  intro F hF
  obtain⟨hs,hx⟩:=caps.mp (stock_le hF)
  exact caps.mpr ⟨hs,WeightCap.mono hx hu⟩
 refine⟨U-L₁,?_⟩
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap h.joint (h.sloped.trans hu) hp hb (show m-e*j-j≤t by omega)
  (stock k a w z q₀ L₀ d n) he
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z q₀ L₀ d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ L₀ d n↔
  F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z q₀ L₀ d n≤ stock k a w z q₀ L₀ d n:=
 fun _ hf=>hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n):=
 Submodule.finiteDimensional_of_le reserve_leC
variable[Fintype ι]
theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 choose B hB using fun i=>h.fee hh hH (hp i) d n
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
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
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>hB i
end
end Aster71.Bevel
end
end
end BevelReserve
end
section
set_option autoImplicit false
section BevelPile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
def count(a w z q₀ L₀:ℕ):=(tiles a w z q₀ L₀).card
def shelf(k:Type)[Field k](l a w z q₀ L₀:ℕ):=Banner.palette l (frame k a w z q₀ L₀)
def stack(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):=Banner.palette l (stock k a w z q₀ L₀ 0 h)
theorem in_shelf:P∈shelf k l a w z q₀ L₀↔P.natDegree≤l∧ ∀i,P.coeff i∈frame k a w z q₀ L₀:=
 mem_palette
theorem in_stack:P∈stack k l a w z q₀ L₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈stock k a w z q₀ L₀ 0 h:=
 mem_palette
theorem stack_le:stack k l a w z q₀ L₀ h≤ shelf k l a w z q₀ L₀:=palette_mono le_rfl stock_le
theorem stock_full:stock k a w z q₀ L₀ d n≤physical k a w w d n:=by
 intro F hf
 refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx=>⟨?_,(series_mem.mp hf x hx).2⟩)
 exact(mem_filter.mp (series_mem.mp hf x hx).1).1
theorem stack_full:stack k l a w z q₀ L₀ h≤ slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀ L₀≤rack k l a w:=
 palette_mono le_rfl (fun _ hf=>(Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ L₀ h):=
 Submodule.finiteDimensional_of_le stack_full
theorem stack_dim(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):
  finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀):=by
 rw[stack,palette_dim,stock_dim,volume]
 simp[count,smul_eq_mul,mul_comm]
theorem cell_mono(ha:a≤b)(hs:L₀≤L₁):
  frame k a w z q₀ L₀≤frame k b w z q₀ L₁:=by
 intro F hF
 refine member.mpr fun x hx=> ?_
 have h:=member.mp hF x hx
 rw[tile] at h ⊢
 omega
theorem shelf_product(hF:F∈frame k b u r r₀ L₁)(hP:P∈shelf k l a w z q₀ L₀):
  LC F*P∈shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀):=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem shelf_const(D:Polynomial k)(hP:P∈shelf k l a w z q₀ L₀):
  LC (cc D)*P∈shelf k l a w z q₀ L₀:=by
 have hc:cc D∈frame k 0 0 0 0 0:=caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩
 simpa only[zero_add] using shelf_product hc hP
theorem thin(hh:0<h):
  F∈stock k a w z q₀ L₀ 0 h↔F∈frame k a w z q₀ L₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨stock_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp hF x hx,by simpa using hg x⟩
theorem paint(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈frame k a w z q₀ L₀):repaint f F∈frame k a w z q₀ L₀:=by
 refine member.mpr fun x hx=>member.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])
theorem divide_cell(hD:0<D.natDegree)(hF:F∈frame k a w z q₀ L₀):
  ∃G∈stock k a w z q₀ L₀ 0 D.natDegree,∃R∈frame k a w z q₀ L₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,paint _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem divide_shelf(hD:0<D.natDegree)(hP:P∈shelf k l a w z q₀ L₀):
  ∃Q∈stack k l a w z q₀ L₀ D.natDegree,∃S∈shelf k l a w z q₀ L₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 have hp (i:Fin (l+1)):=divide_cell hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):stock k a w z q₀ L₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):frame k a w z q₀ L₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low rows₀ hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end Aster71.Bevel
end
end
end BevelPile
section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
theorem first_var:xx 0∈frame k 1 0 0 0 1:=by
 refine member.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[tile,ord_eq,deg_eq]
 simp[Finsupp.single_apply]
theorem raise_cell(hh:0<h)(hF:F∈stock k a w z q₀ L₀ 0 h):
  xx 0*F∈stock k (a+1) w z q₀ (L₀+1) 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product first_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _
theorem drop_cell(hh:0<h)(hF:xx 0*F∈stock k a w z q₀ L₀ 0 h):
  F∈stock k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→F=0):=by
 have ht:=Banner.drop_column hh (stock_full hF)
 refine⟨stock_mem.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(stock_mem.mp hF _ hz).1
 rw[tile,deg_eq] at he
 have hx':=(phys_mem.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw[deg_eq];omega⟩,hx'.2⟩
theorem stock_mono(ha:a≤b)(hs:L₀≤L₁):stock k a w z q₀ L₀ 0 h≤ stock k b w z q₀ L₁ 0 h:=by
 intro F hF
 refine stock_mem.mpr fun x hx=>⟨?_,(stock_mem.mp hF x hx).2⟩
 exact member.mp (cell_mono ha hs (stock_le hF)) x hx
theorem raise_one(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ (L₀+1) h:=by
 obtain⟨hd,hc⟩:=in_stack.mp hP
 refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)
theorem drop_coeff(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h)(i:ℕ):
  P.coeff i∈stock k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-1) (a-1) w z q₀ (L₀-1) h∧(a=0→ P=0):=by
 refine⟨in_stack.mpr ⟨?_,fun i=>(drop_coeff hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_stack.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_coeff hh hP i).2 ha
theorem raise_many(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ (L₀+b) h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_one hh ih
theorem drop_many(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-b) (a-b) w z q₀ (L₀-b) h∧(a<b→ P=0):=by
 induction b generalizing l a L₀ with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  simp only[Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)
def remainderCell(k:Type)[Field k](l a w z q₀ L₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥
theorem remainder_eq(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  stack k l a w z q₀ L₀ D.natDegree⊓atPole D b =
   (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD (stack_full hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_many hD hp
   rw[remainderCell]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderCell] at hP
 split at hP
 · rename_i ha
   have hh:=raise_many hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end Aster71.Bevel
end
end
end BevelTangent
section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
def poleImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ L₀).map (testPole D b)
def topImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)
def endImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ L₀).map (liftPole D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  poleImg D l a w z q₀ L₀ b=topImg D l a w z q₀ L₀ b⊔endImg D l a w z q₀ L₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_shelf hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono stack_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,shelf_const D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Disjoint (topImg D l a w z q₀ L₀ b) (endImg D l a w z q₀ L₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD (stack_full hP)
 rw[←pole_eq_zero,map_sub,he,sub_self]
instance top_finite:Module.Finite k (topImg D l a w z q₀ L₀ b):=by
 unfold topImg
 infer_instance
def deficit(l a w z q₀ L₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0
theorem end_finite(hn:D≠0)(ih:Module.Finite k (poleImg D l a w z q₀ L₀ b)):
  Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem end_rank(hn:D≠0)(l a w z q₀ L₀ b:ℕ):
  finrank k (endImg D l a w z q₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ L₀ b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp
theorem base_rank(D:Polynomial k)(l a w z q₀ L₀:ℕ):poleImg D l a w z q₀ L₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top
theorem all_finite(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Module.Finite k (poleImg D l a w z q₀ L₀ b):=by
 induction b with
 | zero=>rw[base_rank];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=
   end_finite hn ih
  rw[decompose hD]
  exact finite_sup (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1)) top_finite ht
theorem rank_step(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  finrank k (poleImg D l a w z q₀ L₀ (b+1))=
   finrank k (topImg D l a w z q₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ L₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=all_finite hD l a w z q₀ L₀ b
 have ht:Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=
  end_finite hn hi
 rw[decompose hD]
 have he:= @add_dim k _ _ _ _ (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1))
  top_finite ht (disjoint hD l a w z q₀ L₀ (b+1))
 rw[he]
 exact congrArg (finrank k (topImg D l a w z q₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ L₀ b)
theorem top_rank(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (topImg D l a w z q₀ L₀ b)+D.natDegree*deficit l a w z q₀ L₀ b =
   D.natDegree*((l+1)*count a w z q₀ L₀):=by
 have hr:=image_kernel (M:=Labels k) (stack k l a w z q₀ L₀ D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
 change finrank k (topImg D l a w z q₀ L₀ b)+finrank k (remainderCell k l a w z q₀ L₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[deficit,remainderCell]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,stack_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem rank_depth(hD:0<D.natDegree)(hb:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (poleImg D l a w z q₀ L₀ b)+D.natDegree*(∑j∈range b,deficit l a w z q₀ L₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀ L₀)):=by
 induction b with
 | zero=>rw[base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   top_rank hD hb hs,ih (by omega)]
  ring
end Aster71.Bevel
end
end
end BevelDepth
section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
def degree(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,x.degree
def depth(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 1+x 2+x 3)
def poles(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 0+1).choose 2
def raise0(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def drop0(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem grow(v:ℕ)(x:Shape):drop0 v (raise0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):raise0 v (drop0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem add_cap(x:Shape)(v a w z p L₀:ℕ):
  raise0 v x∈tiles (a+v) w z p (L₀+v)↔x∈tiles a w z p L₀:=by
 rw[tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p ∧
  x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v)↔_
 omega
theorem deficit_sum(hj:j<l)(hs:a≤L₀)(w z p:ℕ):
  deficit l a w z p L₀ (j+1)= ∑x∈tiles a w z p L₀,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(add_cap x (j+1) _ _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change drop0 (j+1) x∈tiles (a-(j+1)) w z p (L₀-(j+1))
     rw[←add_cap _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
     exact h
   · exact fun x _=>grow _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(tiles a w z p L₀).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(tile.mp hx).1
    rw[deg_eq] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem penalty_sum(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem total_loss(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  (∑j∈range b,deficit l a w z p L₀ (j+1))+poles a w z p L₀+(l+1)*depth a w z p L₀ =
  (l+1)*degree a w z p L₀:=by
 have hh:(∑j∈range b,deficit l a w z p L₀ (j+1)) =
   ∑x∈tiles a w z p L₀,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=tiles a w z p L₀)]
  exact sum_congr rfl fun j hj=>deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
 rw[hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(tile.mp hx).1
 rw[deg_eq] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
 ring
theorem exact_rank(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  finrank k (poleImg D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
  D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+poles a w z p L₀):=by
 rw[←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
 ring
end Aster71.Bevel
end
end
end BevelExact
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem chunk_zero{f:ℕ→ℕ}(n l:ℕ)(he:∀k,l≤k→f k=0):
  (∑k∈range n,f k)= ∑k∈range (min n l),f k:=by
 symm
 apply sum_subset (range_mono (min_le_left ..))
 intro i hi h
 rw[mem_range] at hi h
 exact he i (by omega)
theorem pen_poly{k₀:ℕ}(h:v*k₀≤t/4):
  (pen (t-4*(v*k₀)):ℤ)=((t/4:ℕ)+1:ℤ)*↑(t-2*(t/4)) +
   (-↑v*(↑(t-2*(t/4))+2*((t/4:ℕ)+1:ℤ)))*(k₀:ℤ)+(2*(v:ℤ)^2)*(k₀:ℤ)^2:=by
 unfold pen
 rw[show(t-4*(v*k₀))/4=t/4-v*k₀ by omega]
 have hq:2*(v*k₀)≤t-2*(t/4):=by omega
 rw[show t-4*(v*k₀)-2*(t/4-v*k₀)=t-2*(t/4)-2*(v*k₀) by omega,
  Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_sub hq]
 simp only[Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
 ring
theorem weight_poly(r k₀:ℕ):
  (weightRow (4*k₀+r):ℤ) =
   ↑(r/2+1)*↑((r+1)/2+1)+(2*(↑(r/2+1)+↑((r+1)/2+1)))*(k₀:ℤ)+4*(k₀:ℤ)^2:=by
 unfold weightRow
 rw[show(4*k₀+r)/2=2*k₀+r/2 by omega,show(4*k₀+r+1)/2=2*k₀+(r+1)/2 by omega]
 push_cast
 ring
def polyRow(n v x r:ℕ):=
 let t:=x-v*r
 let q:ℤ:= ↑(t/4)
 let a:ℤ:= ↑(r/2+1)
 let b:ℤ:= ↑((r+1)/2+1)
 let d:ℤ:= ↑(t-2*(t/4))
 quadraticSum (a*b) (2*(a+b)) 4 ((q+1)*d) (-↑v*(d+2*(q+1))) (2*(v:ℤ)^2)
  (↑(min ((n+3-r)/4) (t/4/v+1)))
theorem chunk_exact(hv:0<v)(n x r:ℕ):
  60*(chunk (fun j=>weightRow j*pen (x-v*j)) n r:ℤ)=polyRow n v x r:=by
 let t:=x-v*r
 have step (i:ℕ):x-v*(4*i+r)=t-4*(v*i):=by
  unfold t
  rw[Nat.sub_sub,show v*r+4*(v*i)=v*(4*i+r) by ring]
 unfold chunk
 rw[chunk_zero _ (t/4/v+1)]
 · unfold polyRow
   dsimp only
   rw[←quadratic_sum,Nat.cast_sum]
   congr 1
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have ht:i*v≤t/4:=(Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (lt_min_iff.mp hi).2)
   rw[mul_comm] at ht
   rw[Nat.cast_mul,weight_poly,step,pen_poly ht]
 · intro i hi
   have ht:t/4< i*v:=(Nat.div_lt_iff_lt_mul hv).mp (by omega)
   rw[mul_comm] at ht
   dsimp only
   rw[step,show t-4*(v*i)=0 by omega]
   simp[pen]
/-- In this row only the linear coefficient of the second quadratic is negative.
Separate its contribution so all operations inside a ticket reduce on natural numbers. -/
def rowNumerator(a b c d e f n:ℕ):ℕ:=
 let s:=n*(n-1)
 let p:=s*(2*n-1)
 let g:=15*s*s
 60*n*a*d+30*s*b*d+10*p*(a*f+c*d)+g*b*f+2*p*(3*s-1)*c*f
  - e*(30*s*a+10*p*b+g*c)
theorem rowNumerator_eq(a b c d e f n:ℕ):
  rowNumerator a b c d e f n =
  (quadraticSum a b c d (-(e:ℤ)) f n).toNat:=by
 have sub (x y:ℕ):x-y=((x:ℤ)-y).toNat:=by omega
 unfold rowNumerator
 dsimp only
 rw[sub]
 congr 1
 unfold quadraticSum
 match n with
 | 0=>simp
 | 1=>push_cast;ring
 | n+2=>
  have hp:1≤3*((n+2)*(n+2-1)):=
   Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (show 1≤2*(n+2) by omega),
   Nat.cast_sub (show 1≤n+2 by omega)]
  push_cast
  ring
def ticketRow(n v x r:ℕ):=
 let t:=x-v*r
 let q:=t/4
 let a:=r/2+1
 let b:=(r+1)/2+1
 let d:=t-2*q
 rowNumerator (a*b) (2*(a+b)) 4 ((q+1)*d) (v*(d+2*(q+1))) (2*v^2)
  (min ((n+3-r)/4) (q/v+1))
theorem ticketRow_eq(n v x r:ℕ):ticketRow n v x r=(polyRow n v x r).toNat:=by
 unfold ticketRow polyRow
 dsimp only
 rw[rowNumerator_eq]
 push_cast
 rw[neg_mul]
def fastSpan(n v x:ℕ):=
 ((ticketRow n v x 0+ticketRow n v x 2)+(ticketRow n v x 1+ticketRow n v x 3))/60
theorem fastSpan_eq(hv:0<v)(n x:ℕ):fastSpan n v x=spanCharge n v x:=by
 unfold fastSpan spanCharge
 simp only[ticketRow_eq,←chunk_exact hv]
 rw[fours]
 omega
def fastLine(a w y m:ℕ):=
 fastSpan y 2 (m+w+y-(a+1))-fastSpan y 1 (m+w-(a+1))
theorem fastLine_eq(a w y m:ℕ):fastLine a w y m=baseLine a w y m:=by
 rw[fastLine,fastSpan_eq (by decide:0<2),fastSpan_eq (by decide:0<1),←line_eq,
  Nat.add_sub_cancel]
end Aster71.Bevel
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def shadowC(H:Form k)(α β:k)(a w z q₀ m:ℕ):Submodule k (Image α m):=
 (cell k a w z q₀).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC(H:Form k)(α β:k)(a w z q₀ m:ℕ):=
 (shadowC H α β a w z q₀ m).mkQ.comp (channel α β m)
theorem shadow_leC(hb:H∈cell k b u 2 r₀)(ha:b≤a)(hw:u≤w)(hz:2≤z)(hr:r₀≤q₀):
  shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m≤area α β a w z q₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hg
theorem modTest_zeroC:modTestC H α β a w z q₀ m F=0↔
  ∃G∈cell k a w z q₀,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dimC(hp:Precision α β H j)(a w z q₀ m:ℕ):
  finrank k (shadowC H α β a w z q₀ m)=finrank k (area α β a w z q₀ (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_boundC[CharP k 2130706433](hb:H∈cell k b u 2 r₀)(ha:b≤a)
  (hw:u≤w)(hz:2≤z)(hr:r₀≤q₀)(hp:Precision α β H j)(hB:BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤cell k a w z q₀):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) (q₀-r₀) m))+amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j)
   ≤ amount a w z q₀ m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m
 have hl:V≤(cell k a w z q₀).map f:=shadow_leC hb ha hw hz hr
 have h₁:Module.Finite k ((cell k a w z q₀).map f):=area_finite
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j) from
  (shadow_dimC hp _ _ _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((cell k a w z q₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (area_bound ..)
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
section DoubleReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
def stock(k:Type)[Field k](a w l q₀ d n:ℕ):=
 seriesSpace k (Hinge.pool a w l q₀) (fun x=>n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ d n):=space_finite
theorem stock_dim(k:Type)[Field k](a w l q₀ d n:ℕ):
  finrank k (stock k a w l q₀ d n)=Hinge.space a w l q₀ d n:=series_dim ..
theorem stock_mem:F∈stock k a w l q₀ d n↔
  ∀x∈F.support,x∈Hinge.pool a w l q₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[stock,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem stock_le:stock k a w l q₀ d n≤cell k a w l q₀:=
 fun _ hF=>member.mpr fun x hx=>(stock_mem.mp hF x hx).1
theorem stock_iff(hn:0<n):
  F∈stock k a w z q₀ d n↔F∈cell k a w z q₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨stock_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(stock_mem.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure MeterC(b u a w z q₀ r₀ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:2≤z
 joint:r₀≤q₀
 high:∃n,m≤n∧BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n
 localFee:∀j≤b+u,
  amount a w z q₀ (m-e*j)≤δ+amount (a-b) (w-u) (z-2) (q₀-r₀) (m-(e+1)*j)
variable{δ:ℕ}
theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hh:H∈cell k H.totalDegree (Raw.index H) 2 r₀)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((stock k a w z q₀ d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap h.joint hp hb (show m-e*j-j≤t by omega)
  (stock k a w z q₀ d n) stock_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z q₀ d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈stock k a w z q₀ d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ d n↔
  F∈stock k a w z q₀ d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z q₀ d n≤ stock k a w z q₀ d n:=
 fun _ hf=>hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ d n):=
 Submodule.finiteDimensional_of_le reserve_leC
variable[Fintype ι]
theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hh:H∈cell k H.totalDegree (Raw.index H) 2 r₀)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  Hinge.space a w z q₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ d n):=by
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hh hH (hp i) d n
end
end Aster71.DoubleCut
end
end
end DoubleReserve
section DoublePile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def count(a w z q₀:ℕ):=(Hinge.pool a w z q₀).card
def shelf(k:Type)[Field k](l a w z q₀:ℕ):=Banner.palette l (cell k a w z q₀)
def stack(k:Type)[Field k](l a w z q₀ h:ℕ):=Banner.palette l (stock k a w z q₀ 0 h)
theorem in_shelf:P∈shelf k l a w z q₀↔P.natDegree≤l∧ ∀i,P.coeff i∈cell k a w z q₀:=
 mem_palette
theorem in_stack:P∈stack k l a w z q₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈stock k a w z q₀ 0 h:=
 mem_palette
theorem stack_le:stack k l a w z q₀ h≤ shelf k l a w z q₀:=palette_mono le_rfl stock_le
theorem stock_full:stock k a w z q₀ d n≤physical k a w w d n:=fun _ hf=>relax hf
theorem stack_full:stack k l a w z q₀ h≤ slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀≤rack k l a w:=
 palette_mono le_rfl (fun _ hf=>(Clipped.caps.mp (caps.mp hf).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ h):=
 Submodule.finiteDimensional_of_le stack_full
theorem stack_dim(k:Type)[Field k](l a w z q₀ h:ℕ):
  finrank k (stack k l a w z q₀ h)=(l+1)*(h*count a w z q₀):=by
 rw[stack,palette_dim,stock_dim,Hinge.space]
 simp[count,smul_eq_mul,mul_comm]
theorem cell_mono(ha:a≤b):cell k a w z q₀≤cell k b w z q₀:=by
 intro F hF
 exact caps.mpr ⟨box_mono ha le_rfl le_rfl (caps.mp hF).1,(caps.mp hF).2⟩
theorem shelf_product(hF:F∈cell k b u r r₀)(hP:P∈shelf k l a w z q₀):
  LC F*P∈shelf k l (b+a) (u+w) (r+z) (r₀+q₀):=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem shelf_const(D:Polynomial k)(hP:P∈shelf k l a w z q₀):
  LC (cc D)*P∈shelf k l a w z q₀:=by
 have hc:cc D∈cell k 0 0 0 0:=caps.mpr ⟨const_box D,WeightCap.const _⟩
 simpa only[zero_add] using shelf_product hc hP
theorem thin(hh:0<h):
  F∈stock k a w z q₀ 0 h↔F∈cell k a w z q₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨stock_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp hF x hx,by simpa using hg x⟩
theorem paint(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈cell k a w z q₀):repaint f F∈cell k a w z q₀:=by
 refine member.mpr fun x hx=>member.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])
theorem divide_cell(hD:0<D.natDegree)(hF:F∈cell k a w z q₀):
  ∃G∈stock k a w z q₀ 0 D.natDegree,∃R∈cell k a w z q₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,paint _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem divide_shelf(hD:0<D.natDegree)(hP:P∈shelf k l a w z q₀):
  ∃Q∈stack k l a w z q₀ D.natDegree,∃S∈shelf k l a w z q₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 have hp (i:Fin (l+1)):=divide_cell hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):stock k a w z q₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):cell k a w z q₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low rows₀ hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end Aster71.DoubleCut
end
end
end DoublePile
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var:xx 0∈cell k 1 0 0 0:=by
 refine member.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[Hinge.inside,ord_eq,deg_eq]
 simp[Finsupp.single_apply]
theorem raise_cell(hh:0<h)(hF:F∈stock k a w z q₀ 0 h):
  xx 0*F∈stock k (a+1) w z q₀ 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product first_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _
theorem drop_cell(hh:0<h)(hF:xx 0*F∈stock k a w z q₀ 0 h):
  F∈stock k (a-1) w z q₀ 0 h∧(a=0→F=0):=by
 have ht:=Banner.drop_column hh (stock_full hF)
 refine⟨stock_mem.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(stock_mem.mp hF _ hz).1
 rw[Hinge.inside] at he
 have hx':=(phys_mem.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨Hinge.inside.mpr ⟨hy.1,hy.2.1,by omega,by omega⟩,hx'.2⟩
theorem stock_mono(ha:a≤b):stock k a w z q₀ 0 h≤ stock k b w z q₀ 0 h:=by
 intro F hF
 refine stock_mem.mpr fun x hx=>⟨?_,(stock_mem.mp hF x hx).2⟩
 exact member.mp (cell_mono ha (stock_le hF)) x hx
theorem raise_one(hh:0<h)(hP:P∈stack k l a w z q₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ h:=by
 obtain⟨hd,hc⟩:=in_stack.mp hP
 refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact stock_mono (by omega) (hc i)
theorem drop_coeff(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ h)(i:ℕ):
  P.coeff i∈stock k (a-1) w z q₀ 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ h):
  P∈stack k (l-1) (a-1) w z q₀ h∧(a=0→ P=0):=by
 refine⟨in_stack.mpr ⟨?_,fun i=>(drop_coeff hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_stack.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_coeff hh hP i).2 ha
theorem raise_many(hh:0<h)(hP:P∈stack k l a w z q₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_one hh ih
theorem drop_many(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ h):
  P∈stack k (l-b) (a-b) w z q₀ h∧(a<b→ P=0):=by
 induction b generalizing l a with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  rw[Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)
def remainderCell(k:Type)[Field k](l a w z q₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ h else ⊥
theorem remainder_eq(hD:0<D.natDegree)(hl:b≤l)(a w z q₀:ℕ):
  stack k l a w z q₀ D.natDegree⊓atPole D b =
   (remainderCell k l a w z q₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD (stack_full hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_many hD hp
   rw[remainderCell]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderCell] at hP
 split at hP
 · rename_i ha
   have hh:=raise_many hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end Aster71.DoubleCut
end
end
end DoubleTangent
section DoubleDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (shelf k l a w z q₀).map (testPole D b)
def topImg(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (stack k l a w z q₀ D.natDegree).map (testPole D b)
def endImg(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (shelf k l a w z q₀).map (liftPole D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  poleImg D l a w z q₀ b=topImg D l a w z q₀ b⊔endImg D l a w z q₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_shelf hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono stack_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,shelf_const D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  Disjoint (topImg D l a w z q₀ b) (endImg D l a w z q₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD (stack_full hP)
 rw[←pole_eq_zero,map_sub,he,sub_self]
instance top_finite:Module.Finite k (topImg D l a w z q₀ b):=by
 unfold topImg
 infer_instance
def deficit(l a w z q₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ else 0
theorem end_finite(hn:D≠0)(ih:Module.Finite k (poleImg D l a w z q₀ b)):
  Module.Finite k (endImg D l a w z q₀ (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem end_rank(hn:D≠0)(l a w z q₀ b:ℕ):
  finrank k (endImg D l a w z q₀ (b+1))=finrank k (poleImg D l a w z q₀ b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp
theorem base_rank(D:Polynomial k)(l a w z q₀:ℕ):poleImg D l a w z q₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top
theorem all_finite(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  Module.Finite k (poleImg D l a w z q₀ b):=by
 induction b with
 | zero=>rw[base_rank];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (endImg D l a w z q₀ (b+1)):=
   end_finite hn ih
  rw[decompose hD]
  exact finite_sup (topImg D l a w z q₀ (b+1)) (endImg D l a w z q₀ (b+1)) top_finite ht
theorem rank_step(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  finrank k (poleImg D l a w z q₀ (b+1))=
   finrank k (topImg D l a w z q₀ (b+1))+finrank k (poleImg D l a w z q₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=all_finite hD l a w z q₀ b
 have ht:Module.Finite k (endImg D l a w z q₀ (b+1)):=
  end_finite hn hi
 rw[decompose hD]
 have he:= @add_dim k _ _ _ _ (topImg D l a w z q₀ (b+1)) (endImg D l a w z q₀ (b+1))
  top_finite ht (disjoint hD l a w z q₀ (b+1))
 rw[he]
 exact congrArg (finrank k (topImg D l a w z q₀ (b+1)) + ·) (end_rank hn l a w z q₀ b)
theorem top_rank(hD:0<D.natDegree)(hl:b≤l)(a w z q₀:ℕ):
  finrank k (topImg D l a w z q₀ b)+D.natDegree*deficit l a w z q₀ b =
   D.natDegree*((l+1)*count a w z q₀):=by
 have hr:=image_kernel (M:=Labels k) (stack k l a w z q₀ D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[remainder_eq hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
 change finrank k (topImg D l a w z q₀ b)+finrank k (remainderCell k l a w z q₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[deficit,remainderCell]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,stack_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem rank_depth(hD:0<D.natDegree)(hb:b≤l)(a w z q₀:ℕ):
  finrank k (poleImg D l a w z q₀ b)+D.natDegree*(∑j∈range b,deficit l a w z q₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀)):=by
 induction b with
 | zero=>rw[base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   top_rank hD hb,ih (by omega)]
  ring
end Aster71.DoubleCut
end
end
end DoubleDepth
section DoubleExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree(a w z p:ℕ):= ∑x∈Hinge.pool a w z p,x.degree
def depth(a w z p:ℕ):= ∑x∈Hinge.pool a w z p,(x 1+x 2+x 3)
def poles(a w z p:ℕ):= ∑x∈Hinge.pool a w z p,(x 0+1).choose 2
def raise0(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def drop0(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem grow(v:ℕ)(x:Shape):drop0 v (raise0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):raise0 v (drop0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem add_cap(x:Shape)(v a w z p:ℕ):
  raise0 v x∈Hinge.pool (a+v) w z p↔x∈Hinge.pool a w z p:=by
 rw[Hinge.inside,Hinge.inside,ord_eq,deg_eq,ord_eq x,deg_eq x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p)↔_
 omega
theorem deficit_sum(hj:j<l)(a w z p:ℕ):
  deficit l a w z p (j+1)= ∑x∈Hinge.pool a w z p,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(add_cap x (j+1) _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change drop0 (j+1) x∈Hinge.pool (a-(j+1)) w z p
     rw[←add_cap _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he]
     exact h
   · exact fun x _=>grow _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(Hinge.pool a w z p).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(Hinge.inside.mp hx).1
    rw[deg_eq] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem penalty_sum(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem total_loss(ha:a≤b)(hb:b≤l)(w z p:ℕ):
  (∑j∈range b,deficit l a w z p (j+1))+poles a w z p+(l+1)*depth a w z p =
  (l+1)*degree a w z p:=by
 have hh:(∑j∈range b,deficit l a w z p (j+1)) =
   ∑x∈Hinge.pool a w z p,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=Hinge.pool a w z p)]
  exact sum_congr rfl fun j hj=>deficit_sum ((mem_range.mp hj).trans_le hb) a w z p
 rw[hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(Hinge.inside.mp hx).1
 rw[deg_eq] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
 ring
theorem exact_rank(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(w z p:ℕ):
  finrank k (poleImg D l a w z p b)+D.natDegree*((l+1)*degree a w z p)=
  D.natDegree*((l+1)*(b*count a w z p+depth a w z p)+poles a w z p):=by
 rw[←total_loss ha hb,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb]
 ring
end Aster71.DoubleCut
end
end
end DoubleExact
end
section
set_option autoImplicit false
section DoubleBand
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem core_count(a w z:ℕ):count a w z (w/2)=Clipped.mass a w z:=by
 rw[count,Hinge.pool_full,Clipped.mass]
theorem core_degree(a w z:ℕ):degree a w z (w/2)=Clipped.degC a w z:=by
 rw[degree,Hinge.pool_full,Clipped.degC]
theorem core_depth(a w z:ℕ):depth a w z (w/2)=Clipped.derC a w z:=by
 rw[depth,Hinge.pool_full,Clipped.derC]
theorem core_poles(h:Clipped.Fits a w z):poles a w z (w/2)=Clipped.poleC a w z:=by
 let D₀:=(Polynomial.X:Polynomial ℚ)
 have hd:D₀.natDegree=1:=Polynomial.natDegree_X
 have hd':0<D₀.natDegree:=hd.symm ▸ Nat.zero_lt_one
 have h₀:=exact_rank hd' (show a≤a from le_rfl) le_rfl w z (w/2)
 have h₁:=Clipped.rankC hd' h (show a≤a from le_rfl) le_rfl
 have he:cell ℚ a w z (w/2)=box ℚ a w z:=by
  rw[cell,Hinge.pool_full];rfl
 have hr:poleImg D₀ a a w z (w/2) a=Clipped.shortPole D₀ a a w z a:=by
  rw[poleImg,shelf,he];rfl
 rw[hr,core_degree,core_depth,core_count,hd] at h₀
 rw[hd] at h₁
 omega
def agg(a w z p:ℕ)(f:Shape→ℕ):= ∑x∈Hinge.pool a w z p,f x
theorem restore(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(ha:w≤a)
  (f:Shape→ℕ):
  agg a w z (w/2) f=agg a w z p f +
   ∑i∈range (w/2-p),Hinge.band a (p+1+i) (w-2*(p+1+i)) f:=by
 have h:∀n≤w/2-p,agg a w z (p+n) f=agg a w z p f +
   ∑i∈range n,Hinge.band a (p+1+i) (w-2*(p+1+i)) f:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   have hu:=Hinge.pool_step (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
    (by omega:w=_) ha (by omega) (by constructor<;>omega) f
   rw[show p+1+n-1=p+n by omega] at hu
   rw[sum_range_succ,←Nat.add_assoc (agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
   exact hu
 specialize h (w/2-p) le_rfl
 rwa[Nat.add_sub_of_le (by omega:p≤w/2)] at h
def vertex(v:ℤ→ℤ)(r:ℤ):=v r-v (r-1)
theorem along_row(v:ℤ→ℤ)(f:ℕ→ℤ)(h₀:v (-1)=0)(h₁:v (-2)=0)
  (h:∀b≤n,f b=vertex v b-vertex v ((b:ℤ)-1)):
  ∑b∈range (n+1),f b=vertex v n:=by
 induction n with
 | zero=>
  rw[sum_range_one,h 0 le_rfl]
  simp[vertex,h₀,h₁]
 | succ n ih=>
  rw[sum_range_succ,ih (fun b hb=>h b (by omega)),h _ le_rfl,Nat.cast_succ,
   add_sub_cancel_right]
  ring
theorem strips(v:ℤ→ℤ)(h₀:v (-1)=0)(n:ℕ):
  ∑d∈range (n+1),vertex v (n-d:ℕ)=v n:=by
 induction n with
 | zero=>simp[vertex,h₀]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  rw[vertex,Nat.cast_succ,add_sub_cancel_right]
  ring
theorem cross_section(v:ℤ→ℤ)(f:Shape→ℕ)(a p r:ℕ)(M:ℤ)
  (h₀:v (-1)=0)(h₁:v (-2)=0)
  (h:∀d b,d+b≤r →
   M*((∑i∈range (a-b-p+1),f (vec i b (p-d) d)):ℕ) =
    vertex v b-vertex v ((b:ℤ)-1)):
  M*(Hinge.band a p r f:ℤ)=v r:=by
 rw[Hinge.band,Nat.cast_sum,mul_sum,←strips v h₀ r]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[Nat.cast_sum,mul_sum]
 exact along_row _ _ h₀ h₁ fun b hb=>h d b (by omega)
def removed(w p:ℕ)(g:ℤ→ℤ)(M:ℤ):=(Hinge.atEnd w p g/M).toNat
theorem layer_count(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(ha:w≤a)
  (f:Shape→ℕ)(g:ℤ→ℤ)(M:ℤ)(hM:0<M)
  (h:∀P R:ℕ,w=2*P+R→p<P→M*(Hinge.band a P R f:ℤ)=g R-g ((R:ℤ)-2)):
  agg a w z p f=agg a w z (w/2) f-removed w p g M:=by
 rw[restore hp hk hw ha]
 have H:∀n≤w/2-p,M*(∑i∈range n,(Hinge.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
   g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   rw[sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
    show((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
    show(w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
   omega
 specialize H (w/2-p) le_rfl
 rw[show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
 rw[removed,Hinge.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
  Nat.add_sub_cancel]
end Aster71.DoubleCut
end
end
end DoubleBand
section DoubleSums
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem sum_first(n:ℕ):
  2*((∑i∈range (n+1),i:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih]
  push_cast;ring
theorem sum_second(n:ℕ):
  6*((∑i∈range (n+1),(i+1).choose 2:ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,←sum_choose2 (n+1),show(6:ℤ)=3*2 by rfl,
   mul_assoc (3:ℤ) 2,sum_first]
  push_cast;ring
def faceCount(_x:Shape):ℕ:=1
def faceDegree(x:Shape):=x.degree
def faceDepth(x:Shape):=x 1+x 2+x 3
def facePoles(x:Shape):=(x 0+1).choose 2
theorem innerCount(b d p n:ℕ)(hd:d≤p):
  ((∑i∈range (n+1),faceCount (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)+1:=by
 simp[faceCount]
theorem innerDegree(b d p n:ℕ)(hd:d≤p):
  2*((∑i∈range (n+1),faceDegree (vec i b (p-d) d):ℕ):ℤ) =
   ((n:ℤ)+1)*(n+2*(b+p)):=by
 have he (i:ℕ):faceDegree (vec i b (p-d) d)=i+(b+p):=by
  rw[faceDegree,deg_eq]
  change i+b+(p-d)+d=i+(b+p)
  omega
 simp only[he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
 rw[Nat.cast_add,mul_add,sum_first]
 push_cast;ring
theorem innerDepth(b d p n:ℕ)(hd:d≤p):
  ((∑i∈range (n+1),faceDepth (vec i b (p-d) d):ℕ):ℤ)=((n:ℤ)+1)*(b+p):=by
 have he (i:ℕ):faceDepth (vec i b (p-d) d)=b+p:=by
  change b+(p-d)+d=b+p
  omega
 simp only[he,sum_const,card_range,smul_eq_mul]
 push_cast;rfl
theorem innerPoles(b d p n:ℕ)(hd:d≤p):
  6*((∑i∈range (n+1),facePoles (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2):=
 sum_second n
end Aster71.DoubleCut
end
end
end DoubleSums
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zoneCount(a p r:ℤ):=
 let q:=a-p
 16*(r+1)*(r+2)*(3*q-r+3)
def arcCount(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(4*q*r+6*q+r^2+2*r)
theorem zoneCount_eq(ha:2*p+r≤a)(hr:r≤p):
  96*(Hinge.band a p r faceCount:ℤ)=zoneCount a p r:=by
 refine cross_section (zoneCount a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zoneCount]<;>ring
 · simp[zoneCount]<;>ring
 intro d b hd
 rw[innerCount _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zoneCount
 ring
theorem arcCount_eq(ha:2*p+r≤a)(hr:r≤p):
  96*(Hinge.band a p r faceCount:ℤ) =
   arcCount a (2*p+r:ℕ) r-arcCount a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zoneCount_eq ha hr]
 push_cast
 unfold zoneCount arcCount
 ring
def fastCount(a w z p:ℕ):=
 Clipped.massC a w z-removed w p (arcCount a w) 96
theorem fastCount_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  count a w z p=fastCount a w z p:=by
 have he (p:ℕ):count a w z p=agg a w z p faceCount:=by
  simp[agg,faceCount,count]
 rw[he,layer_count hp hk hw hf.tall faceCount (arcCount a w) 96 (by decide) ?_,
  ←he,(core_count a w z),hf.massC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcCount_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zoneDegree(a p r:ℤ):=
 let q:=a-p
 80*(r+1)*(r+2)*(12*p*q-4*p*r+12*p+6*q^2+6*q-r^2+r)
def arcDegree(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(20*q^2*r+30*q^2+40*q*r*w-40*q*r+60*q*w-60*q-4*r^3+10*r^2*w-31*r^2+20*r*w-42*r)
theorem zoneDegree_eq(ha:2*p+r≤a)(hr:r≤p):
  1920*(Hinge.band a p r faceDegree:ℤ)=zoneDegree a p r:=by
 refine cross_section (zoneDegree a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zoneDegree]<;>ring
 · simp[zoneDegree]<;>ring
 intro d b hd
 rw[show(1920:ℤ)=960*2 by rfl,mul_assoc,innerDegree _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zoneDegree
 ring
theorem arcDegree_eq(ha:2*p+r≤a)(hr:r≤p):
  1920*(Hinge.band a p r faceDegree:ℤ) =
   arcDegree a (2*p+r:ℕ) r-arcDegree a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zoneDegree_eq ha hr]
 push_cast
 unfold zoneDegree arcDegree
 ring
def fastDegree(a w z p:ℕ):=
 Clipped.fullC a w z-removed w p (arcDegree a w) 1920
theorem fastDegree_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  degree a w z p=fastDegree a w z p:=by
 have he (p:ℕ):degree a w z p=agg a w z p faceDegree:=by
  rfl
 rw[he,layer_count hp hk hw hf.tall faceDegree (arcDegree a w) 1920 (by decide) ?_,
  ←he,(core_degree a w z),hf.fullC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcDegree_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zoneDepth(a p r:ℤ):=
 let q:=a-p
 80*(r+1)*(r+2)*(6*p*q-2*p*r+6*p+2*q*r-r^2+r)
def arcDepth(a w r:ℤ):=
 let q:=2*a-w+2
 (-(r+2)*(r+4)*(5*q*r^2-20*q*r*w+10*q*r-30*q*w+4*r^3-5*r^2*w+21*r^2-10*r*w+22*r))
theorem zoneDepth_eq(ha:2*p+r≤a)(hr:r≤p):
  960*(Hinge.band a p r faceDepth:ℤ)=zoneDepth a p r:=by
 refine cross_section (zoneDepth a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zoneDepth]<;>ring
 · simp[zoneDepth]<;>ring
 intro d b hd
 rw[innerDepth _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zoneDepth
 ring
theorem arcDepth_eq(ha:2*p+r≤a)(hr:r≤p):
  960*(Hinge.band a p r faceDepth:ℤ) =
   arcDepth a (2*p+r:ℕ) r-arcDepth a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zoneDepth_eq ha hr]
 push_cast
 unfold zoneDepth arcDepth
 ring
def fastDepth(a w z p:ℕ):=
 Clipped.partC a w z-removed w p (arcDepth a w) 960
theorem fastDepth_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  depth a w z p=fastDepth a w z p:=by
 have he (p:ℕ):depth a w z p=agg a w z p faceDepth:=by
  rfl
 rw[he,layer_count hp hk hw hf.tall faceDepth (arcDepth a w) 960 (by decide) ?_,
  ←he,(core_depth a w z),hf.partC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcDepth_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def zonePoles(a p r:ℤ):=
 let q:=a-p
 96*(r+1)*(r+2)*(10*q^3-10*q^2*r+30*q^2+5*q*r^2-15*q*r+20*q-r^3+3*r^2-2*r)
def arcPoles(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(20*q^3*r+30*q^3+15*q^2*r^2+30*q^2*r+12*q*r^3+63*q*r^2-14*q*r-120*q+2*r^4+12*r^3-8*r^2-48*r)
theorem zonePoles_eq(ha:2*p+r≤a)(hr:r≤p):
  11520*(Hinge.band a p r facePoles:ℤ)=zonePoles a p r:=by
 refine cross_section (zonePoles a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[zonePoles]<;>ring
 · simp[zonePoles]<;>ring
 intro d b hd
 rw[show(11520:ℤ)=1920*6 by rfl,mul_assoc,innerPoles _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold zonePoles
 ring
theorem arcPoles_eq(ha:2*p+r≤a)(hr:r≤p):
  11520*(Hinge.band a p r facePoles:ℤ) =
   arcPoles a (2*p+r:ℕ) r-arcPoles a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[zonePoles_eq ha hr]
 push_cast
 unfold zonePoles arcPoles
 ring
def fastPoles(a w z p:ℕ):=
 Clipped.extraC a w z-removed w p (arcPoles a w) 11520
theorem fastPoles_eq(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:Clipped.Fits a w z):
  poles a w z p=fastPoles a w z p:=by
 have he (p:ℕ):poles a w z p=agg a w z p facePoles:=by
  rfl
 rw[he,layer_count hp hk hw hf.tall facePoles (arcPoles a w) 11520 (by decide) ?_,
  ←he,(core_poles hf),hf.extraC]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.tall
   exact arcPoles_eq (by omega) (by omega)
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
section BevelMoment
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item(c d h e n g:ℕ):=c+d*n+h*g+e*(n-g+1).choose 2
theorem pole_twice(n:ℕ):2*(((n+1).choose 2:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
  push_cast;ring
def budgetPoly(a c d h e g x M:ℤ):=
 6*c+3*d*(2*a+1-M)+6*h*g+e*(3*x^2+6*x+2-3*(x+1)*M+M^2)
theorem item_row{g:ℕ}(ha:g+n≤a)(c d h e:ℕ):
  6*((∑i∈range n,item c d h e (a-i) g:ℕ):ℤ) =
   (n:ℤ)*budgetPoly a c d h e g ((a:ℤ)-g) n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
  have he:=pole_twice (a-n-g)
  rw[Nat.cast_sub (by omega:g≤a-n),Nat.cast_sub (by omega:n≤a)] at he
  rw[item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
   Nat.cast_sub (by omega:n≤a)]
  rw[Nat.cast_succ]
  unfold budgetPoly
  linear_combination (3*(e:ℤ))*he
def stepPoly(d h e x M:ℤ):=6*d-12*h+e*(18*x+18-10*M)
theorem shift_poly(a c d h e g x M i:ℤ):
  budgetPoly a c d h e (g-2*i) (x+2*i) (M-2*i) =
  budgetPoly a c d h e g x M+stepPoly d h e x M*i+28*e*i^2:=by
 unfold budgetPoly stepPoly
 ring
def quinticSum(r M A B C n:ℤ):=
 quadraticSum ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
  2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
   5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)
theorem quintic_sum(r M A B C:ℤ)(n:ℕ):
  60*(∑i∈range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
   quinticSum r M A B C n:=by
 induction n with
 | zero=>simp[quinticSum,quadraticSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold quinticSum quadraticSum
  ring
end Aster71.Bevel
end
end
end BevelMoment
section BevelTotals
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
def edgeMoment(a w Y₀ c d h e r:ℕ):=
 let M:ℤ:=(Y₀:ℤ)-r
 let G:ℤ:=(w:ℤ)-r
 let x₀:ℤ:=(a:ℤ)-G
 quinticSum r M (budgetPoly a c d h e G x₀ M)
  (stepPoly d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))
def edgeItem(a w Y₀ c d h e j:ℕ):=
 weightRow j * ∑i∈range (Y₀-j),item c d h e (a-i) (w-j)
theorem moment_sum(ha:3*w≤2*a)(hw:2*Y₀≤w)(hr:r≤1)(c d h e:ℕ):
  360*((∑k∈range ((Y₀+1-r)/2),edgeItem a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
   edgeMoment a w Y₀ c d h e r:=by
 unfold edgeMoment
 dsimp only
 rw[←quintic_sum,Nat.cast_sum,show(360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
 congr 1
 refine sum_congr rfl fun j hj=> ?_
 rw[mem_range] at hj
 have he:2*j+r<Y₀:=by omega
 have hn:w-(2*j+r)+(Y₀-(2*j+r))≤a:=by omega
 rw[edgeItem,Nat.cast_mul,mul_left_comm,item_row hn,weightRow,
  show(2*j+r)/2=j by omega,show(2*j+r+1)/2=j+r by omega,
  Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega:2*j+r≤w)]
 push_cast
 rw[show(Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
   show(w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
   show(a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
   shift_poly]
 ring
def sumByParity(a w Y₀ c d h e:ℕ):=
 (edgeMoment a w Y₀ c d h e 0+edgeMoment a w Y₀ c d h e 1).toNat/360
theorem sumByParity_eq(ha:3*w≤2*a)(hw:2*Y₀≤w)(c d h e:ℕ):
  sumByParity a w Y₀ c d h e=sumRows a w Y₀ (item c d h e):=by
 rw[sumByParity,←moment_sum ha hw (by decide:0≤1),←moment_sum ha hw (by decide:1≤1),
  Nat.sub_zero,Nat.add_sub_cancel]
 change _= ∑j∈range Y₀,edgeItem a w Y₀ c d h e j
 rw[twos (edgeItem a w Y₀ c d h e) Y₀]
 simp only[add_zero]
 omega
/-- The weight of a row contributes only its first three binomial moments. -/
def μOne(r M n:ℤ):=quinticSum r M 3 0 0 n
def μTwo(r M n:ℤ):=quinticSum r M (3*(M-1)) (-6) 0 n
def μThree(r M n:ℤ):=quinticSum r M ((M-1)*(M-2)) (6-4*M) 4 n
theorem splitTier(r M n A B C:ℤ):
  quinticSum r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
  A*μOne r M n+B*μTwo r M n+C*μThree r M n:=by
 unfold μOne μTwo μThree quinticSum quadraticSum
 ring
def leadTier(a w Y₀ c d h e:ℤ):=
 2*(c+d*a+h*(w+1-Y₀))+e*(a+Y₀-w)*(a+Y₀-w-1)
def midTier(a w Y₀ d h e:ℤ):=2*h+4*e-d-3*e*(a+Y₀-w)
theorem tier_formula(r Y₀ n a w c d h e:ℤ):
  quinticSum r (Y₀-r) (budgetPoly a c d h e (w-r) (a-(w-r)) (Y₀-r))
   (stepPoly d h e (a-(w-r)) (Y₀-r)) (28*e) n =
   leadTier a w Y₀ c d h e*μOne r (Y₀-r) n +
   midTier a w Y₀ d h e*μTwo r (Y₀-r) n+(7*e)*μThree r (Y₀-r) n:=by
 rw[←splitTier]
 unfold budgetPoly stepPoly leadTier midTier
 congr 1<;>ring
theorem evenTiers(n:ℤ):
  μOne 0 (2*n) n+μOne 1 (2*n-1) n=60*n*(n+1)^2*(n+2) ∧
  μTwo 0 (2*n) n+μTwo 1 (2*n-1) n=12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
  μThree 0 (2*n) n+μThree 1 (2*n-1) n=2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3):=by
 unfold μOne μTwo μThree quinticSum quadraticSum
 refine⟨?_,?_,?_⟩<;>ring
theorem oddTiers(n:ℤ):
  μOne 0 (2*n+1) (n+1)+μOne 1 (2*n) n=30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
  μTwo 0 (2*n+1) (n+1)+μTwo 1 (2*n) n=12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
  μThree 0 (2*n+1) (n+1)+μThree 1 (2*n) n=2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9):=by
 unfold μOne μTwo μThree quinticSum quadraticSum
 refine⟨?_,?_,?_⟩<;>ring
def binomialTotals(y:ℕ):ℕ×ℕ×ℕ:=
 let n:=y/2
 if y%2=0 then
  (60*n*(n+1)^2*(n+2),12*n*(n+1)*(n+2)*(4*n^2+3*n-2),
   2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3))
 else
  (30*(n+1)*(n+2)*(2*n^2+6*n+3),12*n*(n+1)*(n+2)*(4*n^2+13*n+8),
   2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9))
theorem binomialTotals_eq(y:ℕ):
  μOne 0 y ((↑((y+1)/2:ℕ)))+μOne 1 ((y:ℤ)-1) (↑(y/2))= ↑(binomialTotals y).1 ∧
  μTwo 0 y ((↑((y+1)/2:ℕ)))+μTwo 1 ((y:ℤ)-1) (↑(y/2))= ↑(binomialTotals y).2.1 ∧
  μThree 0 y ((↑((y+1)/2:ℕ)))+μThree 1 ((y:ℤ)-1) (↑(y/2))= ↑(binomialTotals y).2.2:=by
 unfold binomialTotals
 generalize hn:y/2=n
 by_cases he:y%2=0
 · rw[if_pos he,show(y+1)/2=n by omega,show(y:ℤ)=2*(n:ℤ) by omega]
   obtain⟨h₁,h₂,h₃⟩:=evenTiers n
   rw[h₁,h₂,h₃]
   cases n with
   | zero=>norm_num
   | succ n=>
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
     Nat.cast_sub (show 1≤n+1 by omega),
     Nat.cast_sub (show 2≤4*(n+1)^2+3*(n+1) by omega),
     Nat.cast_sub (show 3≤8*(n+1)^2+8*(n+1) by omega)]
    push_cast
    simp
 · rw[if_neg he,show(y+1)/2=n+1 by omega,show(y:ℤ)=2*(n:ℤ)+1 by omega,
    Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
   obtain⟨h₁,h₂,h₃⟩:=oddTiers n
   rw[h₁,h₂,h₃]
   cases n with
   | zero=>norm_num
   | succ n=>
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
     Nat.cast_sub (show 9≤8*(n+1)^2+16*(n+1) by omega)]
    push_cast
    simp
def fastRows(a w y c d h e:ℕ):=
 if y=0 then 0 else
 let x:=a+y-w
 let(u,v,t):=binomialTotals y
 ((2*(c+d*a+h*(w+1))+e*x*x)*u+(2*h+4*e)*v+7*e*t -
  ((2*h*y+e*x)*u+(d+3*e*x)*v))/360
theorem tier_sum(a w y c d h e:ℕ):
  edgeMoment a w y c d h e 0+edgeMoment a w y c d h e 1 =
  leadTier a w y c d h e * ↑(binomialTotals y).1 +
  midTier a w y d h e * ↑(binomialTotals y).2.1+(7*(e:ℤ))*↑(binomialTotals y).2.2:=by
 obtain⟨h₁,h₂,h₃⟩:=binomialTotals_eq y
 unfold edgeMoment
 dsimp only
 rw[tier_formula,tier_formula,←h₁,←h₂,←h₃]
 rw[Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
 ring
theorem packed_eq{a w:ℕ}(ha:w≤a)(y c d h e:ℕ):
  fastRows a w y c d h e=sumByParity a w y c d h e:=by
 unfold fastRows sumByParity
 rw[tier_sum]
 split
 · subst y
   norm_num[binomialTotals]
 · dsimp only
   have sub (x y:ℕ):x-y=((x:ℤ)-y).toNat:=by omega
   rw[sub]
   congr 2
   unfold leadTier midTier
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
   push_cast
   ring
theorem fastRows_eq(ha:3*w≤2*a)(hw:2*Y₀≤w)(c d h e:ℕ):
  fastRows a w Y₀ c d h e=sumRows a w Y₀ (item c d h e):=by
 rw[packed_eq (by omega:w≤a),sumByParity_eq ha hw]
end Aster71.Bevel
end
end
end BevelTotals
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def bulk(a w z p m:ℕ):= ∑x∈Hinge.pool a w z p,Hinge.charge w z p m x
theorem wide_pool(hp:w≤2*p+1)(a z:ℕ):Hinge.pool a w z p=Contact.entries a w z:=by
 ext x
 rw[Hinge.inside,entry,ord_eq]
 omega
theorem wide_bulk(hp:w≤2*p+1)(a z m:ℕ):bulk a w z p m=cost a w z m:=by
 rw[bulk,wide_pool hp,cost]
 refine sum_congr rfl fun x hx=> ?_
 have hw:=(entry.mp hx).2.1
 rw[ord_eq] at hw
 unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
 rw[Hinge.saturation (by omega:w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]
theorem wide_entries(hz:w≤z)(a:ℕ):Contact.entries a w z=Contact.entries a w w:=by
 ext x
 rw[entry,entry,ord_eq]
 omega
theorem saved_wide(hz:w≤z)(hw:b+2*c+3*d≤w)(a:ℕ):
  Tickets.saved w z a b c d=Tickets.saved w w a b c d:=by
 apply le_antisymm
 · rw[Tickets.unbounded hw,Tickets.saved]
   apply Nat.add_le_add_left
   exact le_min (le_trans (min_le_left ..) (min_le_left ..))
    (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
     (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
      (le_trans (min_le_right ..) (min_le_left ..))))
      (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
 · unfold Tickets.saved Tickets.gain Tickets.limit
   gcongr
theorem full_bulk(hp:w≤2*p+1)(hz:w≤z)(a m:ℕ):
  bulk a w z p m=cost a w w m:=by
 rw[wide_bulk hp,cost,wide_entries hz,cost]
 refine sum_congr rfl fun x hx=> ?_
 have hw:=(entry.mp hx).2.1
 rw[ord_eq] at hw
 unfold Contact.loss Tickets.fee
 rw[saved_wide hz hw]
theorem crop_balance(hp:w≤2*p+1)(h:Clipped.BalancedC a w z n):
  DoubleCut.BalancedC a w z p n:=by
 refine⟨h.1,?_⟩
 change bulk a w z p n≤_
 rw[wide_bulk hp,Hinge.space,wide_pool hp]
 exact h.2
theorem full_balance(hp:w≤2*p+1)(hz:w≤z)(h:Balanced a w n):
  DoubleCut.BalancedC a w z p n:=by
 refine⟨h.1,?_⟩
 change bulk a w z p n≤_
 rw[full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
 exact h.2
end Aster71.Bevel
end
end
section
set_option autoImplicit false
section BevelLedger
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Biv Banner
variable{Y₀:ℕ}
theorem edge_area(hp:w≤2*p+1)(hz:w≤z)(a:ℕ):
  Hinge.pool a w z p=Contact.entries a w w:=by
 rw[wide_pool hp,wide_entries hz]
theorem poles_full(ha:w≤a)(hp:w≤2*p+1)(hz:w≤z):
  DoubleCut.poles a w z p=poleBox a w:=by
 let D₀:=(Polynomial.X:Polynomial ℚ)
 have hd:D₀.natDegree=1:=Polynomial.natDegree_X
 have hd':0<D₀.natDegree:=hd.symm ▸ Nat.zero_lt_one
 have h₀:=DoubleCut.exact_rank hd' (show a≤a from le_rfl) le_rfl w z p
 have h₁:=Banner.full_rank hd' ha (show a≤a from le_rfl) le_rfl
 have he:DoubleCut.cell ℚ a w z p=box ℚ a w w:=by
  rw[DoubleCut.cell,edge_area hp hz];rfl
 have hr:DoubleCut.poleImg D₀ a a w z p a=Banner.poleImage D₀ a a w a:=by
  rw[DoubleCut.poleImg,DoubleCut.shelf,he];rfl
 rw[hr,DoubleCut.degree,DoubleCut.depth,DoubleCut.count,edge_area hp hz,hd] at h₀
 rw[degBox,derBox,sizeBox,hd] at h₁
 omega
inductive Model(a w z p:ℕ):Prop
 | plain (ha:w≤a) (hp:w≤2*p+1) (hz:w≤z)
 | cropped (hp:w≤2*p+1) (hf:Clipped.Fits a w z)
 | both (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (hf:Clipped.Fits a w z)
def baseCount(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then massFast a w else Clipped.massC a w z
 else DoubleCut.fastCount a w z p
theorem baseCount_eq(h:Model a w z p):baseCount a w z p=DoubleCut.count a w z p:=by
 unfold baseCount
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[DoubleCut.count,edge_area hp hz,←mass_fast ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.massC,←DoubleCut.core_count,
   DoubleCut.count,DoubleCut.count,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_count,hf.massC]
  rw[if_neg he,DoubleCut.fastCount_eq hp hk hw hf]
def baseDegree(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then degFast a w else Clipped.fullC a w z
 else DoubleCut.fastDegree a w z p
theorem baseDegree_eq(h:Model a w z p):baseDegree a w z p=DoubleCut.degree a w z p:=by
 unfold baseDegree
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[DoubleCut.degree,edge_area hp hz,←deg_fast ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.fullC,←DoubleCut.core_degree,
   DoubleCut.degree,DoubleCut.degree,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_degree,hf.fullC]
  rw[if_neg he,DoubleCut.fastDegree_eq hp hk hw hf]
def baseDepth(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then derFast a w else Clipped.partC a w z
 else DoubleCut.fastDepth a w z p
theorem baseDepth_eq(h:Model a w z p):baseDepth a w z p=DoubleCut.depth a w z p:=by
 unfold baseDepth
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[DoubleCut.depth,edge_area hp hz,←der_fast ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.partC,←DoubleCut.core_depth,
   DoubleCut.depth,DoubleCut.depth,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_depth,hf.partC]
  rw[if_neg he,DoubleCut.fastDepth_eq hp hk hw hf]
def basePoles(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then poleFast a w else Clipped.extraC a w z
 else DoubleCut.fastPoles a w z p
theorem basePoles_eq(h:Model a w z p):basePoles a w z p=DoubleCut.poles a w z p:=by
 unfold basePoles
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[poles_full ha hp hz,pole_fast ha]
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.extraC,←DoubleCut.core_poles hf,
   DoubleCut.poles,DoubleCut.poles,Hinge.pool_full,wide_pool hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),DoubleCut.core_poles hf,hf.extraC]
  rw[if_neg he,DoubleCut.fastPoles_eq hp hk hw hf]
end Aster71.Bevel
end
end
end BevelLedger
section BevelActual
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
theorem tiles_eq(a w z p L:ℕ):
  tiles a w z p L=tiles a w z p (a+w-(a+w-L)):=by
 ext x
 rw[tile,tile,ord_eq]
 omega
theorem first_eq(x:Shape):x.degree-(x 1+x 2+x 3)=x 0:=by
 rw[deg_eq]
 omega
def valueCount(a w z p L:ℕ):=
 baseCount a w z p-fastRows a w (a+w-L) 1 0 0 0
theorem valueCount_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valueCount a w z p L=count a w z p L:=by
 have he:=loss_eq hf (item 1 0 0 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valueCount,baseCount_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 1 0 0 0)
 omega
def valueDegree(a w z p L:ℕ):=
 baseDegree a w z p-fastRows a w (a+w-L) 0 1 0 0
theorem valueDegree_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valueDegree a w z p L=degree a w z p L:=by
 have he:=loss_eq hf (item 0 1 0 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valueDegree,baseDegree_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 0 1 0 0)
 omega
def valueDepth(a w z p L:ℕ):=
 baseDepth a w z p-fastRows a w (a+w-L) 0 0 1 0
theorem valueDepth_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valueDepth a w z p L=depth a w z p L:=by
 have he:=loss_eq hf (item 0 0 1 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valueDepth,baseDepth_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.depth,depth,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 0 0 1 0)
 omega
def valuePoles(a w z p L:ℕ):=
 basePoles a w z p-fastRows a w (a+w-L) 0 0 0 1
theorem valuePoles_eq(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  valuePoles a w z p L=poles a w z p L:=by
 have he:=loss_eq hf (item 0 0 0 1)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
 rw[valuePoles,basePoles_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.poles,poles,tiles_eq a w z p L]
 conv at he=>
  rhs
  arg 2
  change sumRows a w (a+w-L) (item 0 0 0 1)
 omega
end Aster71.Bevel
end
end
end BevelActual
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false

section BevelStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
theorem rack_cC (hF : F ∈ frame k a w z q₀ L₀) : LC F ∈ shelf k 0 a w z q₀ L₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀ L₀) : P*LV ∈ shelf k (l+1) a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀ L₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ L₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ L₀ ≤ shelf k (l+1) a w z q₀ L₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀ L₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ L₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀ L₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀ L₀) :
    A.swap l P ∈ shelf k l a w z q₀ L₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ L₀ d n : ℕ) :
    n*count a w z q₀ L₀ ≤ volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ L₀ : ℕ) :
    n*count a w z q₀ L₀ = volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ frame k c u t₀ r₀ L₁) (hc : c≤a) (hu : u≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hL : L₁≤L₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) : LC H*P ∈ shelf k l a w z q₀ L₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ≤ Banner.palette l (stock k a w z q₀ L₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hL : L₁≤L₀)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ L₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) a) ≤
      finrank k (poleImg D l a w z q₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ L₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ L₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hL hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Aster71.Bevel
end
end
end BevelStore

section BevelCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
def creditC (l a w z q₀ L₀ t₀ r₀ L₁ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)

def debitC (l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree a w z q₀ L₀+h*depth a w z q₀ L₀+262144*δ+c)+h*poles a w z q₀ L₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ L₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ L₀ =
      volume (a-b) w z q₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ L₀+L*count (a-b) w z q₀ L₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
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
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Aster71.Bevel
end
end
end BevelCash
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def topPair{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree DoubleCut.tag F
theorem pair_mul(hf:F≠0)(hg:G≠0):topPair (F*G)=topPair F+topPair G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:Form k):topPair (φ T)=topPair T:=by
  unfold topPair weightedTotalDegree φ
  rw[base_support]
 rw[←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (he F) (he G)
def topSlope{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree slope F
theorem slope_mul(hf:F≠0)(hg:G≠0):topSlope (F*G)=topSlope F+topSlope G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:Form k):topSlope (φ T)=topSlope T:=by
  unfold topSlope weightedTotalDegree φ
  rw[base_support]
 rw[←he,map_mul,topSlope,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem joint_box:F∈frame k a w z q₀ L₀↔
  F.totalDegree≤a∧Raw.index F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀∧topSlope F≤L₀:=by
 rw[caps,DoubleCut.caps,Clipped.clipped_box,topPair,topSlope]
 simp only[weightedTotalDegree,Finset.sup_le_iff,WeightCap]
 tauto
theorem index_caps(H:Form k):
  Clipped.endWeight H≤Raw.index H∧topPair H≤Raw.index H:=by
 constructor
 · refine Finset.sup_le fun x hx=> ?_
   rw[Clipped.tag_eq]
   have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   rw[ord_eq] at he
   omega
 · refine Finset.sup_le fun x hx=> ?_
   rw[DoubleCut.tag_eq]
   have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   rw[ord_eq] at he
   omega
theorem slope_range(H:Form k):H.totalDegree≤topSlope H ∧
  topSlope H≤H.totalDegree+Raw.index H:=by
 constructor
 · refine Finset.sup_le fun x hx=> ?_
   have he:Finsupp.weight slope x≤topSlope H:=Finset.le_sup (f:=fun x:Shape=>Finsupp.weight slope x) hx
   rw[slope_eq] at he
   change x.degree≤topSlope H
   omega
 · refine Finset.sup_le fun x hx=> ?_
   rw[slope_eq]
   have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   have ht:x.degree≤H.totalDegree:=le_totalDegree hx
   rw[ord_eq] at he
   omega
def multipleC(H:Form k)(a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):=
 (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n):=by
 unfold multipleC
 infer_instance
theorem multiple_dimC(H:Form k)(a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):
  finrank k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
   volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H):=by
 rw[←stock_dim k]
 exact Submodule.finrank_map_le ..
theorem factor_physicalC(ht:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hF:F∈stock k a w z q₀ L₀ d n)(hd:H∣F):
  F∈multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(stock_iff hn).mp hF
 rw[joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
  Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,slope_mul h₁ h₂] at hb
 rw[altitude_mul h₁ h₂] at hh
 have⟨hv,hq⟩:=index_caps G
 have hs:=(slope_range G).2
 refine⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (Labels k)}
theorem layer_stopC(htop:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤Banner.palette l (stock k a w z q₀ L₀ d n))
  (hh:∀P∈Banner.layer V H l a w d n r,LC H∣P):
  finrank k (Banner.layer V H l a w d n r)≤(l+1)*volume (a-H.totalDegree)
   (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H):=by
 have he:Banner.layer V H l a w d n r≤Banner.palette l (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physicalC htop hp₀ hsl (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dimC ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}
theorem sieveC[Module.Finite k V](hz:faithful H E ρ)(htop:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤Banner.palette l (stock k a w z q₀ L₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
   (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E ρ (Banner.layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈Banner.layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl stock_full)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due w (fun t=>(l+1)*fees t) bdr) (m:=bdr w) hz
  (fun r _=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))
end Aster71.Bevel
end
end
section
set_option autoImplicit false

section DoubleStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ cell k a w z q₀) : LC F ∈ shelf k 0 a w z q₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀) : P*LV ∈ shelf k (l+1) a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ ≤ shelf k (l+1) a w z q₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀) :
    A.swap l P ∈ shelf k l a w z q₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ d n : ℕ) :
    n*count a w z q₀ ≤ Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ : ℕ) :
    n*count a w z q₀ = Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Hinge.inside.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ cell k c u 2 r₀) (hc : c≤a) (hu : u≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-2) (q₀-r₀)) : LC H*P ∈ shelf k l a w z q₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ r₀ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ r₀ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ r₀ d n ≤ Banner.palette l (stock k a w z q₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ r₀ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ r₀ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) a) ≤
      finrank k (poleImg D l a w z q₀ a)+finrank k (store pin msg μ H D π l a w z q₀ r₀ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Aster71.DoubleCut
end
end
end DoubleStore

section DoubleCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ r₀ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
    h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*poles (a-b) (w-u) (z-2) (q₀-r₀)

def debitC (l a w z q₀ r₀ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*poles a w z q₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ =
      Hinge.space (a-b) w z q₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀+L*count (a-b) w z q₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ r₀ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ r₀ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ r₀ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-2) (q₀-r₀) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl (w-u) (z-2) (q₀-r₀)
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀) (count (a-b) (w-u) (z-2) (q₀-r₀))
    (degree a w z q₀) (degree (a-b) (w-u) (z-2) (q₀-r₀)) (depth a w z q₀) (depth (a-b) (w-u) (z-2) (q₀-r₀))
    (poles a w z q₀) (poles (a-b) (w-u) (z-2) (q₀-r₀)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Aster71.DoubleCut
end
end
end DoubleCash
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def topPair{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree tag F
theorem pair_mul(hf:F≠0)(hg:G≠0):topPair (F*G)=topPair F+topPair G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:Form k):topPair (φ T)=topPair T:=by
  unfold topPair weightedTotalDegree φ
  rw[base_support]
 rw[←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem joint_box:F∈cell k a w z q₀↔
  F.totalDegree≤a∧Raw.index F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀:=by
 rw[caps,Clipped.clipped_box,topPair,weightedTotalDegree,Finset.sup_le_iff]
 tauto
def multipleC(H:Form k)(a w z q₀ r₀ d n:ℕ):=
 (stock k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z q₀ r₀ d n):=by
 unfold multipleC
 infer_instance
theorem multiple_dimC(H:Form k)(a w z q₀ r₀ d n:ℕ):
  finrank k (multipleC H a w z q₀ r₀ d n) ≤
   Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d (n-altitude d H):=by
 rw[←stock_dim k]
 exact Submodule.finrank_map_le ..
theorem factor_physicalC(ht:Clipped.endWeight H=2)(hp:topPair H=r₀)(hF:F∈stock k a w z q₀ d n)(hd:H∣F):
  F∈multipleC H a w z q₀ r₀ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(stock_iff hn).mp hF
 rw[joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
  Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,ht,pair_mul h₁ h₂,hp] at hb
 rw[altitude_mul h₁ h₂] at hh
 refine⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (Labels k)}
theorem layer_stopC(htop:Clipped.endWeight H=2)(hp₀:topPair H=r₀)(hv:V≤Banner.palette l (stock k a w z q₀ d n))
  (hh:∀P∈layer V H l a w d n r,LC H∣P):
  finrank k (layer V H l a w d n r)≤(l+1)*Hinge.space (a-H.totalDegree)
   (w-Raw.index H) (z-2) (q₀-r₀) d (n-Raw.altitude d H):=by
 have he:layer V H l a w d n r≤Banner.palette l (multipleC H a w z q₀ r₀ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physicalC htop hp₀ (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dimC ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}
theorem sieveC[Module.Finite k V](hz:faithful H E ρ)(htop:Clipped.endWeight H=2)(hp₀:topPair H=r₀)(hv:V≤Banner.palette l (stock k a w z q₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H)
   (z-2) (q₀-r₀) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E ρ (layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl stock_full)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due w (fun t=>(l+1)*fees t) bdr) (m:=bdr w) hz
  (fun r _=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hv hs)))
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
section DoubleStrip
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rate(r₀:ℕ)(i:Coord):=if r₀=2 then 2*tag i else Banner.scale i
def mark(r₀:ℕ)(x:Shape):=Finsupp.weight (rate r₀) x
def spanIndex(r₀:ℕ)(F:MvPolynomial Coord E):=weightedTotalDegree (rate r₀) F
theorem mark_eq(r₀:ℕ)(x:Shape):
  mark r₀ x=2*x 2+(if r₀=2 then 2 else 3)*x 3:=by
 by_cases he:r₀=2
 · rw[mark,Finsupp.weight_eq_sum]
   simp[Fin.sum_univ_succ,smul_eq_mul,rate,he,tag];ring
 · have hr:rate r₀=Banner.scale:=by funext i;simp[rate,he]
   simpa only[mark,hr,he,ite_false,Banner.tail] using Banner.tail_eq x
def stripC(a w z q₀ r₀ r:ℕ):=(Hinge.pool a w z q₀).filter (fun x=>mark r₀ x<r)
def tailBoxC(E:Type)[Field E](a w z q₀ r₀ r:ℕ):=
 restrictSupport E (↑(stripC a w z q₀ r₀ r):Set Shape)
theorem strip_memC:x∈stripC a w z q₀ r₀ r↔x.degree≤a∧ord x≤w∧x 3≤z∧x 2+x 3≤q₀∧mark r₀ x<r:=by
 rw[stripC,mem_filter,Hinge.inside,ord_eq]
 omega
theorem tail_memC:F∈tailBoxC E a w z q₀ r₀ r↔ ∀x∈F.support,x∈stripC a w z q₀ r₀ r:=
 mem_restrictSupport_iff E
theorem tail_monoC(a w z q₀ r₀:ℕ):Monotone (tailBoxC E a w z q₀ r₀):=by
 intro r s hrs F hF
 refine tail_memC.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,hj,ht⟩:=strip_memC.mp (tail_memC.mp hF x hx)
 exact strip_memC.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩
theorem tail_iffC(hn:F≠0):F∈tailBoxC E a w z q₀ r₀ r↔
  F.totalDegree≤a∧idx F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀∧spanIndex r₀ F<r:=by
 rw[tail_memC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight (rate r₀) y)
   refine⟨Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).2.1,?_,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(Clipped.tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
   · exact Finset.sup_le fun x hx=>(tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.2.1
   rw[spanIndex,weightedTotalDegree,hg]
   exact(strip_memC.mp (h x hx)).2.2.2.2
 rintro ⟨ha,hw,hz,hq,hr⟩ x hx
 exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (Clipped.tag_eq x).symm.le.trans ((highest Clipped.tag F _ hx).trans hz),
  (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hq),
  (highest (rate r₀) F _ hx).trans_lt hr⟩
instance tail_finite_spaceC:Module.Finite E (tailBoxC E a w z q₀ r₀ r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_sizeC(E:Type)[Field E](a w z q₀ r₀ r:ℕ):
  finrank E (tailBoxC E a w z q₀ r₀ r)=(stripC a w z q₀ r₀ r).card:=by
 rw[tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTailC(H:MvPolynomial Coord E)(a w z q₀ r₀ r:ℕ):=
 tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)
def tailViewC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀ r:ℕ):=
 (tailBoxC E a w z q₀ r₀ r).map φ.toLinearMap
instance view_finiteC:Module.Finite E (tailViewC φ a w z q₀ r₀ r):=by
 unfold tailViewC
 infer_instance
theorem tail_productC(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀):
  H*F∈tailBoxC E a w z q₀ r₀ r↔F∈residualTailC H a w z q₀ r₀ r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
  idx,spanIndex,topPair,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 simp only[idx,spanIndex,topPair,Clipped.endWeight] at ht hu hq ⊢
 omega
theorem tail_kernelC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)
  (r:ℕ):tailBoxC E a w z q₀ r₀ r⊓LinearMap.ker φ.toLinearMap =
   (residualTailC H a w z q₀ r₀ r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBoxC E a w z q₀ r₀ r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_productC hh hb hu ht hz hq hv).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_productC hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sumC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)
  (r:ℕ):finrank E (tailViewC φ a w z q₀ r₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)).card =
   (stripC a w z q₀ r₀ r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz hq hv,inj_map_dim _ hx,
  residualTailC,tail_sizeC,tail_sizeC] at hg
 exact hg
end
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rowC(a w z q₀ r₀ q t:ℕ):=(Hinge.pool a w z q₀).filter (fun x=>mark r₀ x+q=t)
theorem row_splitC(a w z q₀ r₀ q t:ℕ):
  (stripC a w z q₀ r₀ (t+1-q)).card=(stripC a w z q₀ r₀ (t-q)).card+(rowC a w z q₀ r₀ q t).card:=by
 have he:stripC a w z q₀ r₀ (t+1-q)=stripC a w z q₀ r₀ (t-q) ∪ rowC a w z q₀ r₀ q t:=by
  ext x
  by_cases hx:x∈Hinge.pool a w z q₀<;>simp[rowC,stripC,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀:ℕ):
  Monotone (tailViewC φ a w z q₀ r₀):=
 fun _ _ hrs=>Submodule.map_mono (tail_monoC a w z q₀ r₀ hrs)
theorem view_startC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀:ℕ):
  tailViewC φ a w z q₀ r₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def incrementC(a w z q₀ r₀ b u q t:ℕ):=(rowC a w z q₀ r₀ 0 t).card-(rowC (a-b) (w-u) (z-2) (q₀-r₀) r₀ q t).card
theorem view_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)(t:ℕ):
  finrank E (tailViewC φ a w z q₀ r₀ (t+1))=finrank E (tailViewC φ a w z q₀ r₀ t)+
   incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t ∧
  (rowC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (spanIndex r₀ H) t).card≤(rowC a w z q₀ r₀ 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_monoC φ a w z q₀ r₀ (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sumC hp hh hb hu ht hz hq hv t
 have h₂:=tail_rank_sumC hp hh hb hu ht hz hq hv (t+1)
 have he:=row_splitC a w z q₀ r₀ 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_splitC,he] at h₂
 unfold incrementC
 omega
def roofC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀ t:ℕ):=
 Banner.palette l (tailViewC φ a w z q₀ r₀ t)
theorem roof_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀:ℕ):
  Monotone (roofC φ l a w z q₀ r₀):=fun _ _ ht=>palette_mono le_rfl (view_monoC φ a w z q₀ r₀ ht)
theorem roof_startC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀:ℕ):roofC φ l a w z q₀ r₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roofC,view_startC] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finiteC:Module.Finite E (roofC φ l a w z q₀ r₀ t):=palette_finite
theorem roof_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)(l t:ℕ):
  finrank E (roofC φ l a w z q₀ r₀ (t+1))=finrank E (roofC φ l a w z q₀ r₀ t)+
   (l+1)*incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t:=by
 rw[roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz hq hv t).1,mul_add]
end
end Aster71.DoubleCut
end
end
end DoubleStrip
section DoubleInterpolation
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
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
theorem base_top(H:Form k):Clipped.endWeight (toE H)=Clipped.endWeight H:=by
 unfold Clipped.endWeight weightedTotalDegree
 rw[base_support]
theorem base_pair(H:Form k):topPair (toE H)=topPair H:=by
 unfold topPair weightedTotalDegree
 rw[base_support]
theorem span_width(ht:Clipped.endWeight H=2)(hu:Raw.index H=6)(hq:topPair H=r₀):
  spanIndex r₀ (toE H)=2*r₀:=by
 have h₁:Clipped.endWeight (toE H)=2:=(base_top H).trans ht
 have h₂:topPair (toE H)=r₀:=(base_pair H).trans hq
 have h₃:idx (toE H)=6:=(base_index H).trans hu
 have hm:∀x∈(toE H).support,x 2+x 3≤r₀:=by
  intro x hx
  rw[←tag_eq]
  exact(highest tag _ _ hx).trans h₂.le
 have hu':∀x∈(toE H).support,2*x 2+3*x 3≤6:=by
  intro x hx
  have he:ord x≤6:=(highest Fin.val _ _ hx).trans h₃.le
  rw[ord_eq] at he
  omega
 have he:2≤r₀:=by
  rw[←h₁]
  exact Finset.sup_le fun x hx=>by rw[Clipped.tag_eq];have:=hm x hx;omega
 apply le_antisymm
 · refine Finset.sup_le fun x hx=> ?_
   change mark r₀ x≤_
   rw[mark_eq];have:=hm x hx;have:=hu' x hx;split<;>omega
 have hz:topPair (toE H)≤ spanIndex r₀ (toE H)/2:=by
  refine Finset.sup_le fun x hx=> ?_
  rw[tag_eq]
  have hx':mark r₀ x≤ spanIndex r₀ (toE H):=highest _ _ _ hx
  rw[mark_eq] at hx'
  split at hx'<;>omega
 omega
theorem project_capC(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈shelf k l a w z q₀):
  Banner.project k φ P∈roofC φ l a w z q₀ r₀ (w+1):=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_memC.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,hz,hq⟩:=Hinge.inside.mp (member.mp (hf i) _ hx)
 refine strip_memC.mpr ⟨ha,hw,hz,hq,?_⟩
 rw[mark_eq];rw[ord_eq] at hw;split<;>omega
structure Funded(b u L h l a w z q₀ r₀ m e δ c:ℕ):Prop where
 meter:MeterC b u a w z q₀ r₀ m e δ
 labels:a≤l
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateC(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)
  (hp:∀P∈shelf k l a w z q₀,π P∈shelf k l a w z q₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ r₀ m e δ c)
  (ht: ∑t∈range (w+1),
   incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (spanIndex r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roofC φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀ from ⟨le_rfl,le_rfl,hZ.le,hQ.le⟩)
 have h₁:=archive_surplusC hh hD hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((base_top H).trans hZ) hM.meter.cap ((base_pair H).trans hQ) hM.meter.joint l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) hZ hQ store_le
  (roof_startC φ l a w z q₀ r₀) (roof_monoC φ l a w z q₀ r₀)
  (fun _=>roof_finiteC) (fun t _=>hr t)
  (fun P hP=>project_capC φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.DoubleCut
end
end
end DoubleInterpolation
end
section
set_option autoImplicit false
section DoubleRowThree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Biv
def markAt(r c d:ℕ):=2*c+(if r=2 then 2 else 3)*d
def plate(w z p r t:ℕ):=(sheets w).filter fun x=>
 x.2.2.1≤z∧x.2.1+x.2.2.1≤p∧markAt r x.2.1 x.2.2.1=t
theorem plate_mem:(b,c,d,s)∈plate w z p r t↔
  b+2*c+3*d+s=w∧d≤z∧c+d≤p∧markAt r c d=t:=by
 rw[plate,mem_filter,sheet_mem]
def weight(a w z p r t:ℕ):= ∑x∈plate w z p r t,(a+1-prefixDegree x)
theorem row_eq(a w z p r q t:ℕ):
  (rowC a w z p r q t).card=if q≤t then weight a w z p r (t-q) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧mark r x+q=t then 1 else 0
   have he:(rowC a w z p r q t).card= ∑x∈Contact.entries a w w,f x:=by
    have he:rowC a w z p r q t=(Contact.entries a w w).filter
      (fun x=>x 3≤z∧x 2+x 3≤p∧mark r x+q=t):=by
     ext x
     simp only[rowC,mem_filter,Hinge.inside,entry,ord_eq]
     omega
    rw[he];simp[f]
   rw[he,weight,plate,sum_filter]
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   have hw (i:ℕ):mark r (vec i b c d)=markAt r c d:=by rw[mark_eq];rfl
   simp only[f,hw]
   change (∑_∈range (a+1-(b+c+d)),if d≤z∧c+d≤p∧markAt r c d+q=t then 1 else 0) =
    if d≤z∧c+d≤p∧markAt r c d=t-q then a+1-(b+c+d) else 0
   simp[show(markAt r c d+q=t)=(markAt r c d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem descending{k:ℕ}{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
theorem ascending(m k:ℕ):
  ∑i∈range m,(k+1+2*i)=m*(k+m):=by
 rw[sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
  mul_comm 2 (∑i∈range m,i),sum_range_id_mul_two]
 cases m with
 | zero=>simp
 | succ m=>rw[Nat.succ_sub_one];ring
def start(p t:ℕ):=max (t%2) (t-2*p)
def length(z p t:ℕ):=(min z (t/3)+2-start p t)/2
def last3(p t i:ℕ):=start p t+2*i
def prev3(p t i:ℕ):=(t-3*last3 p t i)/2
def plot3(w p t:ℕ)(x:ℕ×ℕ):Cell:=
 (x.2,prev3 p t x.1,last3 p t x.1,w-t-x.2)
theorem start_parity(p t:ℕ):(start p t)%2=t%2:=by
 unfold start;omega
theorem three_data(hi:i<length z p t):
  last3 p t i≤z∧prev3 p t i+last3 p t i≤p∧2*prev3 p t i+3*last3 p t i=t:=by
 unfold length at hi
 have hh:t≤start p t+2*p:=by unfold start;omega
 have:=start_parity p t
 unfold prev3 last3
 omega
theorem three_back(hd:d≤z)(hp:c+d≤p)(ht:2*c+3*d=t):
  (d-start p t)/2<length z p t∧last3 p t ((d-start p t)/2)=d ∧
  prev3 p t ((d-start p t)/2)=c:=by
 have hs:start p t≤d:=by unfold start;omega
 have:=start_parity p t
 unfold length prev3 last3
 omega
theorem three_sum(a w z p t:ℕ):
  weight a w z p 3 t =
   ∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i)):=by
 symm
 rw[←sum_product',weight]
 refine sum_bij' (fun x _=>plot3 w p t x) (fun y _=>((y.2.2.1-start p t)/2,y.1))
  ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨i,j⟩ hij
   simp only[mem_product,mem_range] at hij
   rw[plot3,plate_mem]
   have he:=three_data hij.1
   exact⟨by simp only;omega,he⟩
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   obtain⟨he,hz,hp,ht⟩:=h
   change 2*c+3*d=t at ht
   exact mem_product.mpr ⟨mem_range.mpr (three_back hz hp ht).1,mem_range.mpr (by omega)⟩
 · rintro ⟨i,j⟩ _
   simp only[plot3,last3,Prod.mk.injEq,and_true];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   obtain⟨he,hz,hp,ht⟩:=h
   change 2*c+3*d=t at ht
   obtain⟨_,hh,hg⟩:=three_back hz hp ht
   simp only[plot3,hh,hg,Prod.mk.injEq,true_and];omega
def vol3(a w z p t:ℕ):=
 (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w)/2
theorem three_closed(ha:w≤a)(z p t:ℕ):
  weight a w z p 3 t=vol3 a w z p t:=by
 rw[three_sum]
 have hs:∀i<length z p t,
   2*(∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*(2*a+1+start p t-w+1+2*i):=by
  intro i hi
  refine descending fun j hj=> ?_
  have h:=three_data hi
  have he:last3 p t i=start p t+2*i:=rfl
  omega
 have he:
   2*(∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>hs i (mem_range.mp hi)),←mul_sum,ascending,
   mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
 rw[vol3,←he,Nat.mul_div_cancel_left _ (by decide)]
end Aster71.DoubleCut
end
end
end DoubleRowThree
section DoubleRowTwo
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Biv
def choices(w z t:ℕ):=min (w-t) (min z (t/2))+1
def plot2(w t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t/2-x.1,x.1,w-t-x.1-x.2)
theorem two_sum(ht:t≤w)(he:t%2=0)(hp:t≤2*p)(a z:ℕ):
  weight a w z p 2 t =
   ∑i∈range (choices w z t),∑j∈range (w-t-i+1),(a+1-(j+t/2)):=by
 symm
 rw[sum_sigma',weight]
 refine sum_bij' (fun x _=>plot2 w t x) (fun y _=>⟨y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,choices] at hij
   rw[plot2,plate_mem]
   simp only[markAt,ite_true];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   simp only[markAt,ite_true] at h
   simp only[mem_sigma,mem_range,choices];omega
 · rintro ⟨i,j⟩ _
   rfl
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   simp only[markAt,ite_true] at h
   simp only[plot2,Prod.mk.injEq,true_and];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,choices] at hij
   change a+1-(j+t/2)=a+1-(j+(t/2-i)+i)
   omega
def integrated(m t n:ℤ):=
 n*(6*t*m+9*t+7+3*n*m-n^2-3*n*t-3*m^2)
def vol2(a w z p t:ℕ):=
 if t≤w∧t%2=0∧t≤2*p then
  (integrated (w-t:ℕ) (a-t/2:ℕ) (choices w z t)/6).toNat
 else 0
theorem fiber2(ha:w≤a)(ht:t≤w)(he:t%2=0)(hi:i≤w-t):
  2*∑j∈range (w-t-i+1),(a+1-(j+t/2)) =
   (w-t-i+1)*(2*(a-t/2)+2-(w-t-i)):=by
 refine descending fun j hj=> ?_
 omega
theorem families(ha:w≤a)(ht:t≤w)(he:t%2=0)(hn:n≤w-t+1):
  6*((∑i∈range n,∑j∈range (w-t-i+1),(a+1-(j+t/2)):ℕ):ℤ) =
   integrated (w-t:ℕ) (a-t/2:ℕ) n:=by
 induction n with
 | zero=>simp[integrated]
 | succ n ih=>
  have hg:(2:ℤ)*((∑j∈range (w-t-n+1),(a+1-(j+t/2)):ℕ):ℤ) =
    ((w-t-n:ℕ)+1:ℤ)*(2*(a-t/2:ℕ)+2-(w-t-n:ℕ):ℤ):=by
   have h:=congrArg (fun y:ℕ=>(y:ℤ)) (fiber2 ha ht he (i:=n) (by omega))
   rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega:w-t-n≤2*(a-t/2)+2),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
   exact h
  rw[Nat.cast_sub (show n≤w-t by omega)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold integrated
  linear_combination 3*hg
theorem two_closed(ha:w≤a)(z p t:ℕ):
  weight a w z p 2 t=vol2 a w z p t:=by
 unfold vol2
 split
 · rename_i h
   obtain⟨ht,he,hp⟩:=h
   rw[two_sum ht he hp,←families ha ht he (n:=choices w z t) (by unfold choices;omega)]
   omega
 · rename_i h
   refine sum_eq_zero fun x hx=> ?_
   obtain⟨b,c,d,s⟩:=x
   rw[plate_mem] at hx
   simp only[markAt,ite_true] at hx
   omega
def volume(a w z p r q t:ℕ):=
 if q≤t then if r=2 then vol2 a w z p (t-q) else vol3 a w z p (t-q) else 0
theorem volume_eq(ha:w≤a)(hr:r=2∨r=3)(z p q t:ℕ):
  (rowC a w z p r q t).card=volume a w z p r q t:=by
 rw[row_eq,volume]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,two_closed ha]
 · rw[if_neg (by decide:¬ (3:ℕ)=2),three_closed ha]
end Aster71.DoubleCut
end
end
end DoubleRowTwo
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Clipped
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def stripC(a w z r:ℕ):=(Contact.entries a w z).filter (fun x=>Banner.tail x<r)
def tailBoxC(E:Type)[Field E](a w z r:ℕ):=
 restrictSupport E (↑(stripC a w z r):Set Shape)
theorem strip_memC:x∈stripC a w z r↔x.degree≤a∧ord x≤w∧x 3≤z∧Banner.tail x<r:=by
 rw[stripC,mem_filter,entry,ord_eq]
 omega
theorem tail_memC:F∈tailBoxC E a w z r↔ ∀x∈F.support,x∈stripC a w z r:=
 mem_restrictSupport_iff E
theorem tail_monoC(a w z:ℕ):Monotone (tailBoxC E a w z):=by
 intro r s hrs F hF
 refine tail_memC.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,ht⟩:=strip_memC.mp (tail_memC.mp hF x hx)
 exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩
theorem tail_iffC(hn:F≠0):F∈tailBoxC E a w z r↔
  F.totalDegree≤a∧idx F≤w∧endWeight F≤z∧width F<r:=by
 rw[tail_memC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).2.1,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
   rw[width,weightedTotalDegree,hg]
   exact(strip_memC.mp (h x hx)).2.2.2
 rintro ⟨ha,hw,hz,hr⟩ x hx
 exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
  (highest scale F _ hx).trans_lt hr⟩
instance tail_finite_spaceC:Module.Finite E (tailBoxC E a w z r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_sizeC(E:Type)[Field E](a w z r:ℕ):
  finrank E (tailBoxC E a w z r)=(stripC a w z r).card:=by
 rw[tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTailC(H:MvPolynomial Coord E)(a w z r:ℕ):=
 tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (r-width H)
def tailViewC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z r:ℕ):=
 (tailBoxC E a w z r).map φ.toLinearMap
instance view_finiteC:Module.Finite E (tailViewC φ a w z r):=by
 unfold tailViewC
 infer_instance
theorem tail_productC(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:endWeight H=2)(hz:2≤z):
  H*F∈tailBoxC E a w z r↔F∈residualTailC H a w z r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
  idx,width,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 simp only[idx,width,endWeight] at ht hu ⊢
 omega
theorem tail_kernelC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:endWeight H=2)(hz:2≤z)
  (r:ℕ):tailBoxC E a w z r⊓LinearMap.ker φ.toLinearMap =
   (residualTailC H a w z r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBoxC E a w z r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sumC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:endWeight H=2)(hz:2≤z)
  (r:ℕ):finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (r-width H)).card =
   (stripC a w z r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
  residualTailC,tail_sizeC,tail_sizeC] at hg
 exact hg
end
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rowC(a w z q t:ℕ):=(Contact.entries a w z).filter (fun x=>Banner.tail x+q=t)
theorem row_splitC(a w z q t:ℕ):
  (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card:=by
 have he:stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w z<;>simp[rowC,stripC,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  Monotone (tailViewC φ a w z):=
 fun _ _ hrs=>Submodule.map_mono (tail_monoC a w z hrs)
theorem view_startC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  tailViewC φ a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def incrementC(a w z b u q t:ℕ):=(rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-2) q t).card
theorem view_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:endWeight H=2)(hz:2≤z)(t:ℕ):
  finrank E (tailViewC φ a w z (t+1))=finrank E (tailViewC φ a w z t)+
   incrementC a w z H.totalDegree (idx H) (width H) t ∧
  (rowC (a-H.totalDegree) (w-idx H) (z-2) (width H) t).card≤(rowC a w z 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sumC hp hh hb hu ht hz t
 have h₂:=tail_rank_sumC hp hh hb hu ht hz (t+1)
 have he:=row_splitC a w z 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_splitC,he] at h₂
 unfold incrementC
 omega
def roofC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z t:ℕ):=
 Banner.palette l (tailViewC φ a w z t)
theorem roof_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):
  Monotone (roofC φ l a w z):=fun _ _ ht=>palette_mono le_rfl (view_monoC φ a w z ht)
theorem roof_startC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):roofC φ l a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roofC,view_startC] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finiteC:Module.Finite E (roofC φ l a w z t):=palette_finite
theorem roof_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:endWeight H=2)(hz:2≤z)(l t:ℕ):
  finrank E (roofC φ l a w z (t+1))=finrank E (roofC φ l a w z t)+
   (l+1)*incrementC a w z H.totalDegree (idx H) (width H) t:=by
 rw[roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]
end
end
section
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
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
theorem base_top(H:Form k):endWeight (toE H)=endWeight H:=by
 unfold endWeight weightedTotalDegree
 rw[base_support]
theorem top_width(ht:endWeight H=2)(hu:Raw.index H=6):
  Banner.width (toE H)=6:=by
 have hv:Banner.width (toE H)≤6:=(width_bound _).trans ((Raw.base_index _).le.trans hu.le)
 apply le_antisymm hv
 have he:endWeight (toE H)=2:=(base_top H).trans ht
 by_contra! hw
 have hu':endWeight (toE H)≤1:=by
  refine Finset.sup_le fun x hx=> ?_
  rw[tag_eq]
  have hh:Banner.tail x≤Banner.width (toE H):=highest scale _ x hx
  rw[tail_eq] at hh
  omega
 omega
theorem project_capC(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rackC k l a w z):
  Banner.project k φ P∈roofC φ l a w z (w+1):=by
 obtain⟨hd,hf⟩:=in_rackC.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_memC.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,hz⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_memC.mpr ⟨ha,hw,hz,by rw[tail_eq];rw[ord_eq] at hw;omega⟩
theorem widen_roof(φ:MvPolynomial Coord E →ₐ[E] L):
  roofC φ l a w z t≤roof φ l a w t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hd,hw,_,ht⟩:=strip_memC.mp (tail_memC.mp hF _ hx)
 exact strip_mem.mpr ⟨hd,hw,ht⟩
structure Funded(b u L h l a w z m e δ c:ℕ):Prop where
 meter:MeterC b u a w z m e δ
 large:Fits a w z
 small:Fits (a-b) (w-u) (z-2)
 labels:a≤l
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateC(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:endWeight H=2)
  (hp:∀P∈rackC k l a w z,π P∈rackC k l a w z)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z m e δ c)
  (ht: ∑t∈range (w+1),
   incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=clipped_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧endWeight H≤2 from ⟨le_rfl,le_rfl,hZ.le⟩)
 have h₁:=archive_surplusC hh hD hM.large hM.small hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((base_top H).trans hZ) hM.meter.cap l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) hZ store_le
  (roof_startC φ l a w z) (roof_monoC φ l a w z)
  (fun _=>roof_finiteC) (fun t _=>hr t)
  (fun P hP=>project_capC φ (palette_mono le_rfl phys_le (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,widen_roof φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end
end
end Aster71.Clipped
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure Funded(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:MeterC b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateFull(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
  (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.Bevel
end
end
end
