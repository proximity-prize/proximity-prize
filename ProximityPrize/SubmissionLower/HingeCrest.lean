import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.SurfaceSection
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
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
   v+1≤j∧j< min u (min (3*i) (m-i))+1:=by clear * -; omega
 have t₂ (j:ℕ):(j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m)↔
   2*i+e+1≤j∧j< min v (min (3*i) (m-i))+1:=by clear * -; omega
 simp only[t₁,t₂,h₁,h₂]
 clear * - hv h₁ h₂; omega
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
   clear * - hn ha hm hu h hu' hi; omega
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
 have hu:raw b c s≤w:=by unfold raw;clear * - hW; omega
 have hv:cut b c s (k-d)≤raw b c s:=by unfold cut raw Tickets.limit;clear * - hW hk; omega
 have hw:3*cut b c s (k-d)≤2*m+(k-d):=by unfold cut Tickets.limit;clear * - hW hm ht hk; omega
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
 · rw[right_hi h,back_iff];clear * - hx h; omega
 · rw[right_lo h,back_iff];clear * - hx h; omega
theorem valid_strip(hx:(b,c,s,j)∈back (3*e+w+3) e):
  strip e (b,c,s,j)∈pos w∧right e (strip e (b,c,s,j))=(b,c,s,j):=by
 rw[back_iff] at hx
 by_cases ht:2*j≤3*s+b
 · have hr:strip e (b,c,s,j)=(j-s-b-1-e,b,c-(j-s-b),2*s-j):=by
    simp only[strip,Prod.mk.injEq,true_and]
    rw[max_eq_left (show 3*j-4*s-2*b≤j-s-b by omega)]
    clear * - hx ht; omega
   rw[hr,right_hi (by clear * - hx ht; omega)]
   simp only[pos,mem_filter,cells_mem,Prod.mk.injEq,true_and]
   clear * - hx ht; omega
 · have hr:strip e (b,c,s,j)=(3*j-4*s-2*b-1-e,6*s+3*b-4*j,c-(j-s-b),j-s-b):=by
    simp only[strip,Prod.mk.injEq,true_and]
    rw[max_eq_right (show j-s-b≤3*j-4*s-2*b by clear * - hx ht; omega)]
    clear * - hx ht; omega
   rw[hr,right_lo (by clear * - hx ht; omega)]
   simp only[pos,mem_filter,cells_mem,Prod.mk.injEq]
   clear * - hx ht; omega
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
     clear * -; omega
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
 unfold I J;clear * - h; omega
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
   clear * - h; omega
 · simp only[readA,I,J,Prod.mk.injEq]
   have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
   have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
   rw[hr,hy]
   unfold W
   simp only[true_and]
   clear * - h hr hy; omega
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
     clear * - h hr hy; omega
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
 clear * - h hr hy; omega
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
set_option linter.all false
set_option Elab.async false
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
   clear * - h; omega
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
set_option linter.all false
set_option Elab.async false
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
 clear * - ha hm hn hj; omega
theorem firstVal_at(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e z+3*d=w)(h:(b,c,s,j)∈hit (W e z) e):
  firstVal m a d (b,c,s,j) =
   (m:ℤ)+1-j-((j+2)/3:ℕ)-((m+b+c+d-j-a:ℕ):ℤ):=by
 rw[hit_mem] at h
 unfold raw at h
 exact firstVal_eq ha hm (by omega) (by clear * - hw h; omega)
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
 have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by clear * -; omega
 have hr':(3+3*r)/2=(1+3*r)/2+1:=by clear * - hr; omega
 have hy:(5*y+2)/3=y+(2*y+2)/3:=by clear * -; omega
 have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by clear * - hy; omega
 have h₀:(3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3:=by simpa using hj 0
 unfold W at hw
 clear * - hw hp hh hr hy h₀; omega
theorem incomeB'(e m r y u:ℕ):
  (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
   ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ) + ↑(countB e (r,y,z,u)) =
   origin m e-weight (r,y,z,u)-2*bias (r,y,z,u)-subC e (r,y,z,u)-subD e (r,y,z,u):=by
 simp only[origin,weight,bias,countB,size,hWeight,yWeight,subC,subD,dropT,gC,gD,leftWeight,
  Nat.zero_mul,one_mul,add_zero]
 have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
 have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
 have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
 have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by clear * -; omega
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
 clear * - hw hh hp; omega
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
    exact⟨⟨h.1,by have hx:=h.2.2;unfold raw at hx;clear * - h hx; omega⟩,h.2⟩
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
 have he:W (k-d) n=w-3*d:=by unfold W;clear * - hw hd; omega
 have hp:layerCost a w k m d=layerCost a w w m d +
   (∑p∈lines (W (k-d) n),∑j∈range (w+1),ink p (k-d) m a d j) +
   (∑p∈lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w):=by
  unfold layerCost
  rw[he,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw[lines_mem] at h
  exact row (by clear * - hw hd h; omega:b+2*c+3*d+s=w) ha hm ht hd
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
  exact ite_eq_right (by clear * - he hx hj; omega)
 have eqx (p:Line) (hx:p∈lines (W (k-d) n)):
   extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
   extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n):=by
  rcases p with ⟨b,c,s⟩
  rw[lines_mem] at hx
  have hu:cut b c s (k-d)≤W (k-d) n:=by unfold cut Tickets.limit;clear * - hd he hx; omega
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
 rw[show w-3*(k+1+d)=n-3*d by clear * - hw hd; omega]
 refine sum_congr rfl ?_
 rintro ⟨b,c,s⟩ h
 rw[lines_mem] at h
 dsimp only
 rw[show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by clear * - ha h; omega]
 refine sum_congr rfl fun i _=> ?_
 rw[Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
  Tickets.unbounded (show b+2*c+3*d≤n by omega)]
 unfold Koala73.Pivot7101.gap
 rw[show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by clear * - hw h; omega]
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
 clear * - hx; omega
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
  clear * - hh hp; omega
 have hb:(∑p∈pos n,tailB x e p) =
   L*(∑_∈pos n,(1:ℤ)) - ∑p∈pos n,(p.1:ℤ) +
   (∑p∈pos n,skew p) - ∑p∈pos n,bias p:=by
  rw[mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl ?_
  rintro ⟨r,y,z,u⟩ hp
  rw[pos,mem_filter,cells_mem] at hp
  simp only[mul_one,L,tailB,skew,bias]
  clear * - hh hp; omega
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
theorem nB3T(p:Shape)(k:ℕ):sub3 k (add3 k p)=p:=by
 exact add_tsub_cancel_right _ _
theorem nc7k(p:Shape)(h:k≤p 3):add3 k (sub3 k p)=p:=by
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
   add3 (k+1) (sub3 (k+1) p)=p:=nc7k p (by have:=(mem_filter.mp hp).2;omega)
 refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _=>nB3T ..) hd ?_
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
   clear * - hw ha hp ho he hv; omega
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
  unfold arg;clear * - hw hm; omega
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
  clear * - hc; omega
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
set_option linter.all false
set_option Elab.async false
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
set_option linter.all false
set_option Elab.async false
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
 clear * - h₄ h₅ h₆; omega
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
 refine⟨by omega,by omega,by omega,by omega,by omega,by clear * - ht h₆; omega,
  by omega,by omega,by omega,by omega,by clear * - ht hu h₁ h₄ h₅ h₆; omega⟩
theorem Phase.previous(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t< i)(hu:b<brim R f J t):
  Seat C R E f (J-1) i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim at hu
 unfold Seat
 refine⟨by omega,by omega,by omega,by omega,by omega,by clear * - ht hu h₁ h₄ h₅ h₆; omega,
  by omega,by omega,by omega,by omega,by clear * - ht hu h₁ h₄ h₅ h₆; omega⟩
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
 clear * - ht hx; omega
theorem Phase.count(hC:2≤C)(h:Phase C R E f J)(ht:t≤R)(hz:J+t≤C+R):
  2*(2*f+J+2*t)≤3*(2*C+R) ∧
  brim R f J t+(C-f)+(f+t)≤2*(2*C+R):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim
 clear * - hC ht hz h₁ h₂ h₃ h₄ h₅ h₆; omega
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
 clear * - hf hf' hm; omega
theorem cap_tally(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)(ha:2*(2*C+R+3*d)≤a)
  (hm:3*(2*C+R+3*d)≤2*m)(hC:2≤C):
  brim R f J t +
    ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t)
    (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t))):=by
 have hy:=h.count hC ht hz
 have h₁:2*f+J+2*t≤ m:=by clear * - hm hy; omega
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
 clear * - ht; omega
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
   exact(in_wedge h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by clear * - hj he hpos; omega⟩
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
   exact⟨hr,he,by omega,by omega,by clear * - hl; omega,by omega⟩
  have hg:=slice_fee phase hC ha hm
  rw[Nat.add_sub_cancel] at hg
  exact hg
 have hx:=hj _ le_rfl (by unfold budget;omega)
 have hp:∀j,before a m (C+d) C R (j+1) =
   before a m (C+d) C R j+saving a m (C+d) C R (j+1):=fun j=>sum_range_succ _ _
 have h₀:budget E (f+1)=budget E f+1∨budget E (f+1)=budget E f+2:=by
  unfold budget;clear * -; omega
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
    clear * - hn hi; omega
  symm
  refine sum_subset (range_mono (show v≤n by omega)) ?_
  intro i _ hi
  simp only[mem_range] at hi
  unfold drop
  clear * - hi; omega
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
 clear * - ht ha; omega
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
 have h:m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1):=by clear * - ht ha hm; omega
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
  exact row_adjust (by omega) (by omega) (by clear * - hC h₀ ht; omega)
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
   unfold gross;clear * - h hc hk; omega
  have h₂:(gross m R t (2*k+1+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+3+3*t):=by
   unfold gross;clear * - h hc hk h₁; omega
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
   unfold gross;clear * - h hc ht hk; omega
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
set_option linter.all false
set_option Elab.async false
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
 rw[saturation (by clear * - h hb; omega:w-(b+2*c+3*d)+b≤2*(p-(c+d))+1)]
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
  rw[mem_filter,mem_range,mem_range];clear * - hw; omega
 rw[hf,total]
 refine sum_nbij' (fun c=>C-c) (fun f=>C-f) ?_ ?_ ?_ ?_ ?_
 · intro c _;rw[mem_range];omega
 · intro f _;rw[mem_range];omega
 · intro c hc;rw[mem_range] at hc;omega
 · intro f hf';rw[mem_range] at hf';omega
 · intro c hc
   rw[mem_range] at hc
   rw[slice,show w-3*d-2*c=R+2*(C-c) by clear * - hw hc; omega,show C-(C-c)=c by omega]
   refine sum_congr rfl fun b hb=> ?_
   rw[mem_range] at hb
   rw[show a+1-(b+c+d)=a-b-c-d+1 by clear * - hw ha hc hb; omega]
   refine sum_congr rfl fun i _=> ?_
   rw[active_eq,show C-(C-c)=c by omega]
   unfold Tickets.Joint.fee Tickets.Joint.saved
   rw[show w-(b+2*c+3*d)=R+2*(C-c)-b by clear * - hw hc hb; omega,
    show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]
end Aster71.Hinge
end
section
set_option linter.all false
set_option Elab.async false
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
  (by omega) (by omega) (by omega) (by omega) (by clear * - hw hk hm hd; omega) (by omega)
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h
 have hx:=signed_layer (C:=P-d) (R:=R-d) (m:=m) (by clear * - hw hk hm hd; omega) (by omega)
 have hf:=face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by clear * - hw hk hd; omega) (by omega) k m
 have hg:=face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by clear * - hw hk hd; omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at hf
 rw[show P-d-1+d=P-1 by clear * - hk hd; omega] at hg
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
   (by omega:w=_) (by exact⟨by omega,by omega,by clear * - hk; omega,by omega⟩) (by omega) ha hm hm'
  rw[show p+1+n-1=p+n by omega] at h
  rw[sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
  clear * - ih h; omega
theorem bill_closed(h:Scope a w k p m):
  12*(bill a w k p m:ℤ)=12*cost a w k m-refund w p m+12*correction a w p m:=by
 have he:=bill_run h (n:=w/2-p) le_rfl
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 rw[show p+(w/2-p)=w/2 by clear * - hp; omega,last_bill (by omega)] at he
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
 exact Nat.mul_le_mul (by omega) (by clear * - hp hb hj; omega)
def peak(a w p m:ℕ):=m+w-(a+p+1)
theorem three_shift(hp:3≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-3) (m-j) +
   tower w p*(peak a w p m*(j+3-b)):=by
 rw[correction,correction,tower,show(w-6)/2-(p-3)=w/2-p by clear * - hp hw; omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-6-2*(p-3+1+i)=w-2*(p+1+i) by clear * - hp; omega,
  show p-3+1+i=p+1+i-3 by omega]
 exact tail_shift (by unfold peak;clear * - hi; omega) (by omega) hb hj
theorem two_shift(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-2) (m-j) +
   tower w p*(peak a w p m*(j+3-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=three_shift (p:=p+1) (by omega) hw hb hj
 rw[show p+1-3=p-2 by omega] at h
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
 clear * - hg x y u v; omega
def test(a w k p b r m e δ j:ℕ):=approved a w k p b r (m-e*j) δ j
theorem checked{e:ℕ}(h:test a w k p b r m e δ j=true):
  bill a w k p (m-e*j)≤δ+bill (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j):=by
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 exact approved_le h
end Aster71.Hinge
end HingePay
end
section
set_option linter.all false
set_option Elab.async false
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
 rw[show t-(a-(R-t)-P+1)=0 by clear * - ha ht; omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at h₁
 rw[←h₁]
 have h₂:(a-(R-t)-P+1)*(P+R-2*t) =
   ∑_i∈range (a-(R-t)-P+1),(P+R-2*t):=by simp
 rw[h₂,head,units,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi;clear * - hp ha hm ht hz hi; omega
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
    intro i hi;rw[mem_range] at hi;unfold payout;clear * - hc ha hm ht hi; omega)
  rw[h,sum_const,card_range,smul_eq_mul]
 have hu:2*(triangle t:ℤ)=(t:ℤ)*(t+1):=by exact_mod_cast triangle_twice t
 rw[hb,high_head (by omega) (by omega) (by omega) ht,spread]
 push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
  Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
  Nat.cast_sub (show C+d≤a-(R-t) by clear * - ha ht; omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
  Nat.cast_sub (show t≤a+1-(C+d) by clear * - hc ha ht; omega)]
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
 clear * - h hs ht; omega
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
 rw[sum_eq_single_of_mem (P-d) (mem_range.mpr (by clear * - hw hr hk hd'; omega)) (by
  intro c _ hc
  exact sum_eq_zero fun b _=>if_neg (by omega:¬ c+d=P))]
 rw[show w-3*d-2*(P-d)=R-d by clear * - hw hr hk hd'; omega]
 refine sum_congr rfl fun b hb=> ?_
 rw[mem_range] at hb
 simp only[g,if_pos (by omega:P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by clear * - hw ha hr hk hd' hb; omega]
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
 clear * - hr hk hd; omega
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
  (by omega) (by omega) (by omega) (by clear * - hw ha hk hd; omega) (by omega)
 have hf:=face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by clear * - hw hk hd; omega) (by omega) k m
 have hg:=face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by clear * - hw hk hd; omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h hf
 rw[show P-d-1+d=P-1 by clear * - hr hk hd; omega] at hg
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
