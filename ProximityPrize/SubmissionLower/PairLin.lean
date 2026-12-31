import ProximityPrize.SubmissionLower.LinearCrop
import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.SlopeGeometry
import ProximityPrize.SubmissionLower.BevelGridTwo
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.SlopeTrim
section
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
variable{a w z p q t y:ℕ}
set_option maxHeartbeats 1800000
def linearMark(c d:ℕ):=c+2*d



def linearLoss(w z q t y:ℕ):=
 if q≤t then
  let m:=ClipLinRows.rem w z (t-q)
  let n:=ClipLinRows.length w z (t-q)
  lossInterval (m+1-n) (m+1) (y-(t-q))
 else 0



end
section
set_option autoImplicit false
set_option linter.all false
open Aster71.Contact Aster71.Banner Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census
open Aster71.Swell
open scoped Classical
local notation "Coord" => Fin 4
variable{a w z p l d c b g Ycap t i x χ:ℕ}{xs:List Node}
set_option maxHeartbeats 1900000
def clippedRank(a w z b g Ycap t:ℕ):=
 (ClipLinRows.plain a w z t-linearLoss w z 0 t Ycap)-
  ((if 3≤t then ClipLinRows.plain (a-b) (w-6) (z-1) (t-3) else 0)-
   linearLoss (w-6) (z-1) 3 t (Ycap+g-6))




structure ClipCard(χ b a w z Ycap g l e c:ℕ) extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l e where
 sizeB:b≤a
 width6:6≤w
 allowY:Ycap≤a-w
 allowResidual:Ycap+g-6≤(a-b)-(w-6)
 supply:∃P:ℕ,LinearPermit b 6 a w P∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),clippedRank a w z b g Ycap t*r t)≤c ∧
  ∀t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l e t (r t)


end
end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Bevel.Tilt
set_option autoImplicit false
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
variable{χ:ℕ}
variable{L₀ L₁ t₀ δ Ycap₀₀ Ycap₀₁ X₀:ℕ}
open Banner
variable{g g₀ g₁ Ycap:ℕ}
set_option maxHeartbeats 1900000
def TrimFunds(b u a w z q₀ t₀ r₀ l d c χ Ycap g L h:ℕ):=
 ∃L₀ m e δ ξ,L₀≤a+w-Ycap∧d+5*ξ≤e ∧
  (ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
  allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ (b+g) m e δ c

def TrimCoverage(b u a w z q₀ t₀ r₀ l d c χ Ycap i j g:ℕ):=
 ∀h L,h≤980→(131071+h)*b≤L→i≤L→ L<j →
  TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h

variable{i':ℕ}


theorem TrimCoverage.join
  (h₀:TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g)
  (h₁:TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap j i' g):
  TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i i' g:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with hj | hj
 · exact h₀ h L hh hd hl hj
 · exact h₁ h L hh hd hj hr

end Aster71.Bevel.Tilt
end
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.SlopeTrim
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial
open scoped Classical
variable{a w z p q t y:ℕ}
def pairedTails(w z p t:ℕ):=(ClipLinRows.tails w z t).filter (fun x=>x.2.1+x.2.2.1≤p)
def pairLength(w z p t:ℕ):=
 min (ClipLinRows.length w z t) (p+ClipLinRows.bound z t+1-t)

theorem pairedTails_mem{b c d s:ℕ}:
  (b,c,d,s)∈pairedTails w z p t↔b+2*c+3*d+s=w∧d≤z∧c+2*d=t∧c+d≤p:=by
 rw[pairedTails,mem_filter,ClipLinRows.tails_mem]
 simp only[and_assoc]


theorem sum_paired(f:Cell→ℕ):
  ∑x∈pairedTails w z p t,f x =
   ∑i∈range (pairLength w z p t),
    ∑j∈range (ClipLinRows.rem w z t-i+1),f (ClipLinRows.plot w z t ⟨i,j⟩):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>ClipLinRows.plot w z t x)
  (fun y _=>⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem] at hij
   rw[ClipLinRows.plot,pairedTails_mem]
   unfold ClipLinRows.rem
   dsimp only
   have hz:=ClipLinRows.bound_le z t
   have ht:=ClipLinRows.bound_mul z t
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[pairedTails_mem] at h
   simp only[mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem]
   obtain⟨h₀,h₁,h₂,hp⟩:=h
   have h₃:=ClipLinRows.le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,pairLength,ClipLinRows.length] at hij
   change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[pairedTails_mem] at h
   simp only[ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
   obtain⟨h₀,h₁,h₂,_⟩:=h
   have h₃:=ClipLinRows.le_bound h₁ (by omega:2*d≤t)
   omega
 · intros
   rfl

def pairedLoss(w z p q t y:ℕ):=
 if q≤t then
  let m:=ClipLinRows.rem w z (t-q)
  let n:=pairLength w z p (t-q)
  lossInterval (m+1-n) (m+1) (y-(t-q))
 else 0



def pairedPlain(a w z p t:ℕ):=
 let m:=ClipLinRows.rem w z t
 let n:=pairLength w z p t
 let h:=2*(a-ClipLinRows.cut z t)+2
 n*(6*(m+1)*(h-m)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem paired_volume(ha:w≤a):
  ∑x∈pairedTails w z p t,(a+1-prefixDegree x)=pairedPlain a w z p t:=by
 rw[sum_paired]
 have hm (i:ℕ) (hi:i∈range (pairLength w z p t)):
   (∑j∈range (ClipLinRows.rem w z t-i+1),
    (a+1-prefixDegree (ClipLinRows.plot w z t ⟨i,j⟩))) =
   ∑j∈range (ClipLinRows.rem w z t-i+1),(a+1-(j+ClipLinRows.cut z t+i)):=by
  refine sum_congr rfl fun j hj=> ?_
  have hb:=ClipLinRows.bound_mul z t
  have hp:=(mem_range.mp hi).trans_le (min_le_left .. : pairLength w z p t≤ClipLinRows.length w z t)
  unfold prefixDegree ClipLinRows.plot ClipLinRows.cut
  dsimp only
  unfold ClipLinRows.length at hp
  omega
 rw[sum_congr rfl hm]
 let m:=ClipLinRows.rem w z t
 let n:=pairLength w z p t
 let h:=2*(a-ClipLinRows.cut z t)+2
 have hbound:n≤ClipLinRows.length w z t:=min_le_left ..
 have hz:m≤h:=by
  have hb:=ClipLinRows.bound_mul z t
  unfold h m ClipLinRows.rem ClipLinRows.cut
  omega
 let L:=6*(m+1)*(h-m)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ)= ↑(h-m):=by unfold h at *;omega
 have he:ClipLinRows.integrated m (↑(h-m:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold ClipLinRows.integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 have hEq:=ClipLinRows.families ha hbound
 rw[hh,he] at hEq
 let B:= ∑i∈range n,∑j∈range (m-i+1),(a+1-(j+ClipLinRows.cut z t+i))
 change 12*(B:ℤ)=(↑(n*L):ℤ)-↑(n*R) at hEq
 have hpos:(0:ℤ)≤12*B:=by positivity
 have hnon:n*R≤n*L:=by
  exact_mod_cast (show(↑(n*R):ℤ)≤↑(n*L) by linarith only[hEq,hpos])
 rw[←Int.ofNat_sub hnon] at hEq
 have hout:12*B=n*L-n*R:=by exact_mod_cast hEq
 change B=n*(L-R)/12
 rw[Nat.mul_sub,←hout]
 omega

theorem paired_bare(ha:w≤a):
  (bareRow a w z p Banner.scaleLin q t).card =
   if q≤t then pairedPlain a w z p (t-q) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq,←paired_volume ha]
   let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧Banner.tailLin x+q=t then 1 else 0
   have he:bareRow a w z p Banner.scaleLin q t =
     (Contact.entries a w w).filter (fun x=>x 3≤z∧x 2+x 3≤p∧Banner.tailLin x+q=t):=by
    ext x
    simp only[bareRow,mem_filter,Hinge.inside,entry,ord_eq]
    change (x.degree≤a∧x 1+2*(x 2)+3*(x 3)≤w∧x 3≤z∧x 2+x 3≤p) ∧
     Banner.tailLin x+q=t↔_
    constructor<;>intro h<;>omega
   rw[he,card_filter]
   simp only[pairedTails,ClipLinRows.tails,←Finset.filter_filter,sum_filter]
   change ∑x∈Contact.entries a w w,f x=_
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   simp_rw [f,Banner.tail_eqLin]
   change ∑_∈range (a+1-(b+c+d)),(if d≤z∧c+d≤p∧c+2*d+q=t then 1 else 0)=_
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by omega),and_left_comm,and_assoc,and_comm]
   by_cases hz:d≤z<;>by_cases hc:c+2*d=t-q<;>by_cases hp:c+d≤p<;>simp[hz,hc,hp,prefixDegree]
 · rw[ite_eq_right hq,card_eq_zero]
   refine eq_empty_of_forall_notMem fun x hx=>hq ?_
   unfold bareRow at hx
   exact(mem_filter.mp hx).2 ▸ Nat.le_add_left _ _



def pairedRank(a w z p b r g Ycap t:ℕ):=
 (pairedPlain a w z p t-pairedLoss w z p 0 t Ycap)-
  ((if 3≤t then pairedPlain (a-b) (w-6) (z-1) (p-r) (t-3) else 0)-
   pairedLoss (w-6) (z-1) (p-r) 3 t (Ycap+g-6))



open Swell


structure PairCard(χ b a w z p r Ycap g l d c:ℕ)
  : Prop extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l d where
 sizeB:b≤a
 width6:6≤w
 allowY:Ycap≤a-w
 allowResidual:Ycap+g-6≤(a-b)-(w-6)
 supply:∃P,LinearPermit b 6 a w P∧ ∃cost:ℕ→ℕ,
  (∑t∈range (w+1),pairedRank a w z p b r g Ycap t*cost t)≤c ∧
  ∀t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l d t (cost t)




end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Swell.PairCalc
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
open Finset
open Aster71.SlopeTrim
open scoped Classical
section
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
def table(a w z p t:ℕ):=
 ∑i∈range (pairLength w z p t),∑j∈range (ClipLinRows.rem w z t-i+1),
  (a+1-(j+ClipLinRows.cut z t+i))

theorem plain_table(ha:w≤a):pairedPlain a w z p t=table a w z p t:=by
 let m:=ClipLinRows.rem w z t
 let n:=pairLength w z p t
 let h:=2*(a-ClipLinRows.cut z t)+2
 have hbound:n≤ClipLinRows.length w z t:=min_le_left ..
 have hz:m≤h:=by
  have hb:=ClipLinRows.bound_mul z t
  unfold h m ClipLinRows.rem ClipLinRows.cut
  omega
 let L:=6*(m+1)*(h-m)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ)= ↑(h-m):=by unfold h at *;omega
 have he:ClipLinRows.integrated m (↑(h-m:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold ClipLinRows.integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 have hEq:=ClipLinRows.families ha hbound
 rw[hh,he] at hEq
 let B:=table a w z p t
 change 12*(B:ℤ)=(↑(n*L):ℤ)-↑(n*R) at hEq
 have hnon:n*R≤n*L:=by
  exact_mod_cast (show(↑(n*R):ℤ)≤↑(n*L) by linarith only[hEq,show(0:ℤ)≤12*B by positivity])
 rw[←Int.ofNat_sub hnon] at hEq
 have hout:12*B=n*L-n*R:=by exact_mod_cast hEq
 change n*(L-R)/12=B
 rw[Nat.mul_sub,←hout]
 omega

def partialRow(a w z p q t:ℕ):=if q≤t then pairedPlain a w z p (t-q) else 0

theorem shrink(ha:w≤a)(hb:b≤a)(hw:6≤w)(hres:w-6≤a-b)
  (hb₀:3≤b)(hz:1≤z)(hp:2≤r)(hr:r≤p):
  partialRow (a-b) (w-6) (z-1) (p-r) 3 t≤partialRow a w z p 0 t:=by
 by_cases ht:3≤t
 · simp only[partialRow,if_pos ht,if_pos (Nat.zero_le _),Nat.sub_zero,plain_table ha,plain_table hres]
   have hbound:ClipLinRows.bound (z-1) (t-3)+1≤ClipLinRows.bound z t ∧
     ClipLinRows.bound z t≤ClipLinRows.bound (z-1) (t-3)+2:=by
    unfold ClipLinRows.bound;omega
   have hlen:pairLength (w-6) (z-1) (p-r) (t-3)≤pairLength w z p t:=by
    unfold pairLength ClipLinRows.length;omega
   have hm:ClipLinRows.rem (w-6) (z-1) (t-3)≤ClipLinRows.rem w z t:=by
    unfold ClipLinRows.rem;omega
   unfold table
   refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun _ _ _=>Nat.zero_le _)) ?_
   refine sum_le_sum fun i _=> ?_
   refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _=>Nat.zero_le _)) ?_
   refine sum_le_sum fun j _=> ?_
   unfold ClipLinRows.cut
   omega
 · simp[partialRow,ht]

def whole(a w z p q t:ℕ):ℤ:=12*(partialRow a w z p q t:ℤ)

def gate(w z p q i j:ℕ):Bool:=
 decide (j≤q∨q+(w+z)/2< i ∨
  (q≤ i∧j≤q+(w+z)/2+1 ∧
   (j≤q+2*z+1∨q+2*z< i) ∧
   (j≤q+p+1∨(q+p< i∧j≤q+(w-p)+1)∨q+(w-p)< i)))

theorem integrated_cubic{f g t:ℕ→ℕ}
  (hf:LinearOn n f)(hg:LinearOn n g)(ht:LinearOn n t):
  Cubic n (fun k=>ClipLinRows.integrated (f k) (g k) (t k)):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 let A:=6*(a+1)*c+3*(a+1+c)+1
 let B:=6*((a+1)*d+b*c)+3*(b+d)
 let C:=6*b*d
 let U:= -3*(a+1+c)-3
 let V:= -3*(b+d)
 refine⟨A*e+U*e^2+2*e^3,
  A*x+B*e+2*e*x*U+V*e^2+6*e^2*x,
  B*x+C*e+U*x^2+2*e*x*V+6*e*x^2,C*x+V*x^2+2*x^3,fun k hk=> ?_⟩
 dsimp only
 rw[hf k hk,hg k hk,ht k hk]
 unfold ClipLinRows.integrated A B C U V
 ring

theorem phase(ha:w≤a)(hz:3*z≤w)(hp:2*p≤w)(he:w≤2*p+z)
  (hc:gate w z p q i j=true):Series (whole a w z p q) 2 i j:=by
 intro r hr
 let n:=many (j-i) 2 r
 let T:=fun k=>i+r+2*k-q
 have hT (k) (hk:k<n):i≤ i+r+2*k∧i+r+2*k<j:=by
  have hstep:=(within (by decide:0<2) hr).mp hk
  omega
 rw[gate,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj,hf,hl⟩
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[whole,partialRow,show ¬q≤ i+r+2*k by omega]
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   have he:pairLength w z p (T k)=0:=by
    unfold pairLength ClipLinRows.length ClipLinRows.bound T
    omega
   simp only[whole,partialRow,if_pos (show q≤ i+r+2*k by omega),pairedPlain]
   change 12*((pairLength w z p (T k)*_/12:ℕ):ℤ)=0
   rw[he];simp
 have hu (k) (hk:k<n):
   2*T k≤w+ClipLinRows.bound z (T k)∧T k≤p+ClipLinRows.bound z (T k) ∧
   T k≤a∧ClipLinRows.bound z (T k)≤T k:=by
  have:=hT k hk
  unfold ClipLinRows.bound T
  omega
 have hlin:LinearOn n (fun k=>ClipLinRows.bound z (T k)):=by
  rcases hf with h|h
  · refine⟨↑((i+r-q)/2:ℕ),1,fun k hk=> ?_⟩
    have:=hT k hk
    unfold ClipLinRows.bound T
    try dsimp only
    omega
  · refine⟨z,0,fun k hk=> ?_⟩
    have:=hT k hk
    unfold ClipLinRows.bound T
    try dsimp only
    omega
 obtain⟨c,d,hlin⟩:=hlin
 have hrem:LinearOn n (fun k=>ClipLinRows.rem w z (T k)):=by
  refine⟨(w:ℤ)+c-2*(i+r-(q:ℤ)),d-4,fun k hk=> ?_⟩
  have:=hu k hk
  unfold ClipLinRows.rem
  rw[Nat.cast_sub this.1,Nat.cast_add,hlin k hk]
  unfold T
  rw[Nat.cast_mul,Nat.cast_sub (by omega:q≤ i+r+2*k)]
  push_cast
  ring
 have hht:LinearOn n (fun k=>2*(a-ClipLinRows.cut z (T k))+2-ClipLinRows.rem w z (T k)):=by
  refine⟨2*(a:ℤ)+2-w+c,d,fun k hk=> ?_⟩
  have hv:=hu k hk
  have eq:2*(a-ClipLinRows.cut z (T k))+2-ClipLinRows.rem w z (T k) =
    2*a+2-w+ClipLinRows.bound z (T k):=by
   unfold ClipLinRows.cut ClipLinRows.rem
   omega
  dsimp only
  rw[eq,Nat.cast_add,hlin k hk,Nat.cast_sub (by omega:w≤2*a+2)]
  push_cast
  ring
 have hn:LinearOn n (fun k=>pairLength w z p (T k)):=by
  rcases hl with h|⟨h,h'⟩|h
  · refine⟨c+1,d,fun k hk=> ?_⟩
    have hv:=hT k hk
    have eq:pairLength w z p (T k)=ClipLinRows.bound z (T k)+1:=by
     unfold pairLength ClipLinRows.length T
     omega
    dsimp only
    rw[eq,Nat.cast_add,hlin k hk]
    push_cast
    ring
  · refine⟨p+c+1-(i+r-(q:ℤ)),d-2,fun k hk=> ?_⟩
    have hv:=hT k hk
    have hu':=hu k hk
    have eq:pairLength w z p (T k)=p+ClipLinRows.bound z (T k)+1-T k:=by
     unfold pairLength ClipLinRows.length
     have hw:p<T k∧T k≤w-p:=by unfold T;omega
     omega
    dsimp only
    rw[eq,Nat.cast_sub (by omega:T k≤p+ClipLinRows.bound z (T k)+1),Nat.cast_add,Nat.cast_add,hlin k hk]
    unfold T
    rw[Nat.cast_sub (by omega:q≤ i+r+2*k)]
    push_cast
    ring
  · obtain⟨u,v,hrem'⟩:=hrem
    refine⟨u+1,v,fun k hk=> ?_⟩
    have hv:=hT k hk
    have hu':=hu k hk
    have eq:pairLength w z p (T k)=ClipLinRows.rem w z (T k)+1:=by
     have hw:w-p<T k:=by unfold T;omega
     unfold pairLength ClipLinRows.length ClipLinRows.rem
     omega
    dsimp only
    rw[eq,Nat.cast_add,hrem' k hk]
    push_cast
    ring
 refine(integrated_cubic hrem hht hn).congr ?_
 intro k hk
 have hv:=hu k hk
 have hh:=hT k hk
 have hlen:pairLength w z p (T k)≤ClipLinRows.length w z (T k):=min_le_left ..
 have he:=ClipLinRows.families ha hlen
 simp only[whole,partialRow,if_pos (show q≤ i+r+2*k by omega),plain_table ha,table]
 change 12*((table a w z p (T k)):ℤ)=_
 refine he.trans ?_
 congr 1
 unfold ClipLinRows.rem ClipLinRows.cut
 omega

end
section
variable{a b c d e h i j k l m n p q r s t u v w x y z g:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 38000
def edges(w z p q:ℕ):=[q,q+p+1,q+(w-p)+1,q+2*z+1,q+(w+z)/2+1]

def addBreak(x:ℕ):List ℕ→ List ℕ
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::addBreak x ys

def sorted:List ℕ→ List ℕ
 | []=>[]
 | x::xs=>addBreak x (sorted xs)

def plan(a w z p b r:ℕ):RowPlan where
 eval:=fun t=>whole a w z p 0 t-whole (a-b) (w-6) (z-1) (p-r) 3 t
 stride:=2
 valid:=fun i j=>gate w z p 0 i j && gate (w-6) (z-1) (p-r) 3 i j
 breaks:=sorted (edges w z p 0 ++ edges (w-6) (z-1) (p-r) 3)

def legal(a w z p b r g:ℕ):=decide
  (w≤a∧b≤a∧6≤w∧w-6≤a-b∧3≤b∧1≤z∧2≤r∧r≤p∧g≤6 ∧
   3*z≤w∧2*p≤w∧w≤2*p+z∧3*(z-1)≤w-6∧2*(p-r)≤w-6∧w-6≤2*(p-r)+(z-1))

theorem sound(hl:legal a w z p b r g=true):
  (plan a w z p b r).Sound (fun t=>2*pairedRank a w z p b r g 0 t):=by
 rw[legal,decide_eq_true_eq] at hl
 obtain⟨ha,hb,hw,hres,hb₀,hz,hp,hr,hg,h₁,h₂,h₃,h₄,h₅,h₆⟩:=hl
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   have hzero (w z p q t:ℕ):pairedLoss w z p q t 0=0:=by
    simp[pairedLoss,lossInterval,lossNumerator]
   have le:=shrink (t:=t) ha hb hw hres hb₀ hz hp hr
   change whole a w z p 0 t-whole (a-b) (w-6) (z-1) (p-r) 3 t=_
   rw[pairedRank,hzero,Nat.zero_add,Nat.sub_eq_zero_of_le hg,hzero,Nat.sub_zero,Nat.sub_zero]
   have ht:partialRow a w z p 0 t=pairedPlain a w z p t:=by simp[partialRow]
   rw[←ht]
   change _=6*((2*(partialRow a w z p 0 t-partialRow (a-b) (w-6) (z-1) (p-r) 3 t):ℕ):ℤ)
   rw[Nat.cast_mul,Nat.cast_sub le]
   unfold whole
   norm_num
   ring
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha h₁ h₂ h₃ hj.1).sub (phase hres h₄ h₅ h₆ hj.2)

def charge(P:RowPlan)(w s i x:ℕ):List Node→Option ℕ
 | []=>P.splitSum (w+1) x 0 1 s P.breaks
 | ⟨j,y⟩::xs=>
  if w<s then some 0 else
  let r:=max s (stop w 5 9 j)
  let d:=j-i
  let b:=y-x
  if i<j∧4*i≤3*s then
   RowPlan.add (P.splitSum r (4*((x:ℤ)*d-i*b)) (3*b) (4*d) s P.breaks)
    (charge P w r j y xs) else none

theorem bill{P:RowPlan}{f:ℕ→ℕ}{xs:List Node}
  (h:P.Sound (fun t=>2*f t))(hs:s≤w+1)
  (hc:charge P w s i x xs=some c):
  2*rowSeries f w 5 9 s i x xs≤c:=by
 induction xs generalizing s i x c with
 | nil=>
  rw[charge] at hc
  have hv:=RowPlan.split_sound h (by decide:0<1) hc (R:=fun _=>x) (by intros;simp)
  rw[sum_Ico_eq_sum_range] at hv
  rw[rowSeries,Contact.loop_eq,mul_sum]
  simp_rw [←mul_assoc]
  exact hv
 | cons v xs ih=>
  obtain⟨j,y⟩:=v
  by_cases he:w<s
  · rw[rowSeries_eq _ (by decide) hs]
    simp[show Ico s (w+1)=∅ by exact Ico_eq_empty_of_le (by omega)]
  rw[charge,if_neg he] at hc
  dsimp only at hc
  split at hc
  · rename_i ha
    obtain⟨m,n,hm,hn,rfl⟩:=RowPlan.add_some hc
    let r:=max s (stop w 5 9 j)
    have hu:r≤w+1:=max_le hs (min_le_left ..)
    rw[rowSeries,mul_add]
    refine add_le_add ?_ (ih hu hn)
    have H:0<4*(j-i):=by omega
    have bound:=RowPlan.split_sound h H hm
     (R:=fun k=>x+(9*k/12-i)*(y-x)/(j-i)) (by
      intro k hk
      rw[mem_Ico] at hk
      have h₀:i≤9*k/12:=by omega
      have h₁:4*(9*k/12-i)≤3*k-4*i:=by omega
      have h₂:=Nat.div_mul_le_self ((9*k/12-i)*(y-x)) (j-i)
      have h₃:4*((9*k/12-i)*(y-x)/(j-i))*(j-i)≤(3*k-4*i)*(y-x):=by
       rw[mul_assoc]
       exact(Nat.mul_le_mul_left 4 h₂).trans (by rw[←mul_assoc];exact Nat.mul_le_mul_right _ h₁)
      have h₄:=Int.ofNat_le.mpr h₃
      simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (show 4*i≤3*k by omega)] at h₄
      rw[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination h₄)
    rw[Contact.loop_eq,mul_sum]
    rw[sum_Ico_eq_sum_range] at bound
    simp_rw [←mul_assoc]
    exact bound
  · contradiction

def approved(a w z p b r g i x c:ℕ)(xs:List Node):=
 legal a w z p b r g &&
  ((charge (plan a w z p b r) (min w ((w+z)/2)) 0 i x xs).any (fun n=>decide (n≤2*c)))

theorem enough{xs:List Node}(hc:approved a w z p b r g i x c xs=true):
  rowSeries (pairedRank a w z p b r g 0) (min w ((w+z)/2)) 5 9 0 i x xs≤c:=by
 rw[approved,Bool.and_eq_true] at hc
 obtain⟨h,he⟩:=hc
 cases hs:charge (plan a w z p b r) (min w ((w+z)/2)) 0 i x xs with
 | none=>rw[hs] at he;contradiction
 | some n=>
  have hv:=bill (sound h) (Nat.zero_le _) hs
  rw[hs] at he
  have hn:n≤2*c:=of_decide_eq_true he
  omega

end
end
section
open Aster71.SlopeTrim Finset
open scoped Classical
variable{a w t y z p q i j k r n:ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 38000
def omittedAt(w z t y i j:ℕ):ℕ:=
 y-t-(ClipLinRows.rem w z t-i-j)
def netCount(a w z t y i j:ℕ):=
 a+1-(j+ClipLinRows.cut z t+i)-omittedAt w z t y i j
def netRows(a w z p t y:ℕ):=
 ∑i∈range (pairLength w z p t),∑j∈range (ClipLinRows.rem w z t-i+1),
  netCount a w z t y i j



def lossZ(w z p q y t:ℕ):ℤ:=12*(pairedLoss w z p q t y:ℤ)

def lossCut(q y i j:ℕ):=decide (j≤q∨q+y≤ i∨(q≤ i∧j≤q+y))

def kept(a w z p q y t:ℕ):=whole a w z p q t-lossZ w z p q y t
def highPlan:RowPlan where
 eval:=fun t=>kept 1450149 581137 169014 262600 0 205516 t -
  kept 1450138 581131 169013 262598 3 205514 t
 stride:=2
 valid:=fun i j=>gate 581137 169014 262600 0 i j && gate 581131 169013 262598 3 i j &&
  lossCut 0 205516 i j && lossCut 3 205514 i j
 breaks:=sorted (edges 581137 169014 262600 0 ++ edges 581131 169013 262598 3 ++ [205516,205517])


abbrev highCost:=pairedRank 1450149 581137 169014 262600 11 2 4 205516

def highCheck(i x c:ℕ)(xs:List Node):=
 (charge highPlan 375075 0 i x xs).any fun n=>decide (n≤2*c)

end
end Aster71.Swell.PairCalc
end
