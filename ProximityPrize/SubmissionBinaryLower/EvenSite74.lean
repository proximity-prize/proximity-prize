import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open BetaKernel.Table
lemma lJ2{k d w a e G C₀ v i b j c f:ℤ}
 (g:jY.cc9 k d w a e G C₀ v i b j 0 0)
 (B:0<=b)(C:b<=i)
 (A:0<=G)(x:G%32=0)(u:c=G-32*((G/32)%2))
 (y:(k-d+w)%16=0)
 (p: -i<=f)(q:f<=d)(o:a-i-1<=2*f)(r:f%2=e):
 aEO i b v k d e w a c (if 0<G then e else 0) G f:=by
 have l:=g.basic
 have low:=g.low
 have S:=g.src
 have P:=g.par
 refine⟨?_,?_,⟨A,x,u,y⟩,⟨p,q,o,r,by omega⟩,?_⟩
 ·have:=g.alW
  have:=g.so
  omega
 ·by_cases h:v=1
  ·exact .inr ⟨h,g.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 ·have z:=g.zero h
  refine .inl ⟨h,if_neg (by omega),(g.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  ·by_cases m:i=1
   ·exact .inr (z.src m)
   exact .inl (by omega)
  ·rcases S with s|s
   ·exact .inl s
   exact .inr (z.gap s)
  ·exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases m:v=1
  ·obtain⟨he,hr,hw,hk⟩:=z.hv m
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have n:0<G:=by omega
 refine .inr ⟨by omega,if_pos n,(g.pos n).1,?_⟩
 obtain t|t:=le_or_gt w (d+i)
 ·exact .inl t
 exact .inr ⟨t,g.amH (by omega) (by omega) (.inr t)⟩
lemma lJ1(data:A.OR B r)(a:aeF A r)(J e:K[X])
 (G:J≠0)(H:e≠0)(q:A.tA B=J^(2^5))(p:B.den=e^(2^5))
 (k:bWq data 5)
 (x:L){g:oY}(b:ax8 D x g)
 {m:ℤ}(c:aaH g (data.Em x m)):
 let n:=data.Em x m
 aEO (Fb D x) (TN D x) (PA D x)
   n.determinantRoot (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection) n.leading (uf0 5 J x)
   (if 0<n.secondNumerator then n.finalSource else 0) n.secondNumerator n.firstCoefficient:=by
 intro n
 obtain⟨_,ai,av⟩:=b.aiF
 change aaH g n at c
 have v:=uk9 5 J G x
 have y:=uk9 5 e H x
 dsimp only at v y
 rw[<- q] at v
 rw[<- p] at y
 have f:32∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr v.2.1
 have z:32∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr y.2.1
 have I:uf0 5 J x=n.secondNumerator-32*((n.secondNumerator/32)%2):=by
  change uf0 5 J x=
    ord x (ext (ji (A.tA B)))-((2^5:ℕ):ℤ)*(ord x (ext (ji (A.tA B)))/((2^5:ℕ):ℤ) % 2)
  have w:((2^5:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=f
  rw[v.2.2.1,mul_sub,Int.mul_ediv_cancel' w]
 have M:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%16=0:=by
  have h:32∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)):=k x m c
  omega
 rw[ai,av]
 have t:=eiT (D:=D) x
 rw[ai] at t
 have u:0<=TN D x:=by unfold TN;split<;>decide
 have C:=data.bYq A B a.p0 a.bn a.qn a.p2 a.q2 a.r2
   a.Tn a.norm a.cap a.aij x
 rw[ai,av] at C
 have j:=data.uso a.p0 a.bn a.qn a.p2 a.q2 a.r2 a.Tn
   a.norm a.width a.cap a.aij x b 1 1 c
 have d:=data.utH a.p2 a.q2 a.r2 1 1 x b c a.bn a.qn j
 rw[map_one,map_one,ord_one] at d
 have N:=eBF c C d
 refine lJ2 N u t c.second_numerator_nonneg
   (Int.dvd_iff_emod_eq_zero.mp f) I M c.uiX ?_ ?_ ?_
 ·have l:=c.cross_polynomial_nonneg
  have o:=c.D_eq
  have s:=c.second_factor
  omega
 ·have l:=c.first_source_simple
  have o:=c.middle_lower
  have s:=c.first_factor
  omega
 have l:=c.second_source_simple
 have o:=c.second_factor
 omega
structure a1T (H i b v k r e w a c j G f:ℤ):Prop where
 base:0<=i/\0<=b/\b<=i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0\/(v=1/\a=1/\w+4<=2*k/\1<=r)
 ords:0<=G/\G%H=0/\c=G-H*((G/H)%2)/\(k-r+w)%(H/2)=0
 fst: -i<=f/\f<=r/\a-i-1<=2*f/\f%2=e/\(r-f)%2=0
 branches:(G=0/\j=0/\2*w-2*i<=a/\(i=0\/e=0)/\w<=r+i/\(e=0\/w<r)/\(0<=w \/ -w<=k) /\
   (v=0\/(e=0/\2<=r/\w<=0/\(0<=w\/1-w<=k)))) \/
   (H<=G/\j=e/\i+v<=e/\(w<=r+i\/(r+i<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))
lemma jdI{H k d w a e G C₀ v i b j c f:ℤ}
 (g:jY.cc9 k d w a e G C₀ v i b j 0 0)
 (C:0<=b)(D:b<=i)
 (l:32<=H)(gap:G=0\/H<=G)(B:0<=G)(y:G%H=0)(x:c=G-H*((G/H)%2))
 (A:(k-d+w)%(H/2)=0)
 (q: -i<=f)(r:f<=d)(p:a-i-1<=2*f)(u:f%2=e):
 a1T H i b v k d e w a c (if 0<G then e else 0) G f:=by
 have m:=g.basic
 have low:=g.low
 have S:=g.src
 have P:=g.par
 refine⟨?_,?_,⟨B,y,x,A⟩,⟨q,r,p,u,by omega⟩,?_⟩
 ·have:=g.alW
  have:=g.so
  omega
 ·by_cases h:v=1
  ·exact .inr ⟨h,g.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 ·have z:=g.zero h
  refine .inl ⟨h,if_neg (by omega),(g.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  ·by_cases n:i=1
   ·exact .inr (z.src n)
   exact .inl (by omega)
  ·rcases S with s|s
   ·exact .inl s
   exact .inr (z.gap s)
  ·exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases n:v=1
  ·obtain⟨he,hr,hw,hk⟩:=z.hv n
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have o:0<G:=by omega
 refine .inr ⟨gap.resolve_left h,if_pos o,(g.pos o).1,?_⟩
 obtain t|t:=le_or_gt w (d+i)
 ·exact .inl t
 exact .inr ⟨t,g.amH (by omega) (by omega) (.inr t)⟩
lemma gca(data:A.OR B r)(a:aeF A r)(j:ℕ)(y:5<=j)(J e:K[X])
 (S:J≠0)(T:e≠0)(C:A.tA B=J^(2^j))(z:B.den=e^(2^j))
 (q:bWq data j)
 (x:L){l:oY}(c:ax8 D x l)
 {m:ℤ}(f:aaH l (data.Em x m)):
 let n:=data.Em x m
 a1T ((2^j:ℕ):ℤ) (Fb D x) (TN D x) (PA D x)
   n.determinantRoot (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection) n.leading (uf0 j J x)
   (if 0<n.secondNumerator then n.finalSource else 0) n.secondNumerator n.firstCoefficient:=by
 intro n
 let H:ℤ:=((2^j:ℕ):ℤ)
 obtain⟨_,ai,av⟩:=c.aiF
 change aaH l n at f
 have G:=uk9 j J S x
 have Q:=uk9 j e T x
 dsimp only at G Q
 rw[<- C] at G
 rw[<- z] at Q
 have k:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr G.2.1
 have w:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr Q.2.1
 have U:uf0 j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
  change uf0 j J x=
    ord x (ext (ji (A.tA B)))-((2^j:ℕ):ℤ)*(ord x (ext (ji (A.tA B)))/((2^j:ℕ):ℤ) % 2)
  have P:((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=k
  rw[G.2.2.1,mul_sub,Int.mul_ediv_cancel' P]
 have i:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%(H/2)=0:=by
  have h:H∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)):=q x m f
  let b:ℤ:=((2^(j-1):ℕ):ℤ)
  have W:j-1+1=j:=by omega
  have d:H=2*b:=by
   dsimp only[H,b]
   rw[<- W,pow_succ]
   push_cast
   ring
  have t:H/2=b:=by rw[d];omega
  rw[t]
  obtain⟨v,hv⟩ := h
  obtain⟨u,hu⟩ := w
  rw[d] at hv hu
  apply Int.dvd_iff_emod_eq_zero.mp
  refine⟨v-2*u,?_⟩
  have V:2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))=2*(b*(v-2*u)):=by
   linear_combination hv-2*hu
  omega
 rw[ai,av]
 have M:=eiT (D:=D) x
 rw[ai] at M
 have N:0<=TN D x:=by unfold TN;split<;>decide
 have R:=data.bYq A B a.p0 a.bn a.qn a.p2 a.q2 a.r2
   a.Tn a.norm a.cap a.aij x
 rw[ai,av] at R
 have p:=data.uso a.p0 a.bn a.qn a.p2 a.q2 a.r2 a.Tn
   a.norm a.width a.cap a.aij x c 1 1 f
 have g:=data.utH a.p2 a.q2 a.r2 1 1 x c f a.bn a.qn p
 rw[map_one,map_one,ord_one] at g
 have F:=eBF f R g
 have O:n.secondNumerator=0\/H<=n.secondNumerator:=by
  rcases G.2.2.2.2.2.1 with h | h
  ·exact .inl (le_antisymm h f.second_numerator_nonneg)
  ·exact .inr h
 have o:32<=H:=by
  have h:32<=(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) y
  dsimp only[H]
  exact_mod_cast h
 refine jdI F N M o O f.second_numerator_nonneg
   (Int.dvd_iff_emod_eq_zero.mp k) U i f.uiX ?_ ?_ ?_
 ·have s:=f.cross_polynomial_nonneg
  have b:=f.D_eq
  have I:=f.second_factor
  omega
 ·have s:=f.first_source_simple
  have b:=f.middle_lower
  have I:=f.first_factor
  omega
 have s:=f.second_source_simple
 have b:=f.second_factor
 omega
