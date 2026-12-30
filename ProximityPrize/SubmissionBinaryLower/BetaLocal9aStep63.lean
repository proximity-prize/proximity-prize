import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
set_option Elab.async false
set_option linter.all false
section UnitBetaEven65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubY ubQ BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
def ucQ (h u:ℤ):=if u = 2*h then u else if h = 2 /\ u = 8 then u else max 0 (u-h)
lemma uBlE {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r}(F:NativeRootLevel data)(s:Finset L) :
  8*(∑ x∈s,ucQ F.order (tauOrder data x)) <=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have f (p:Fld[X]) (pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have h:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=uAd5 (F.d0.map jK) (F.e0.map jK)
   (f _ F.d_nonzero) (f _ F.e_nonzero) (by rw[h];exact f _ F.derivative_nonzero) s
 rw[h,natDegree_map_eq_of_injective (jK).injective] at b;have d:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
 have bound (x:L) (_:x∈s) :
   ucQ F.order (tauOrder data x) <=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.root_order]
  generalize (F.d0.map jK).rootMultiplicity x = n
  unfold ucQ;split_ifs with e v
  . have en:(n:ℤ)=2:=mul_left_cancel₀ d.ne' (e.trans (mul_comm _ _))
    rw[en];norm_num
  . have en:(n:ℤ)=4:=by
      obtain ⟨h₂,h₈⟩:=v;rw[h₂] at h₈;omega
    rw[en,v.1];norm_num
  refine max_le (mul_nonneg d.le (by omega)) ?_
  rw[<- mul_sub_one];exact mul_le_mul_of_nonneg_left (by omega) d.le
 have a:=Finset.sum_le_sum bound;rw[<-Finset.mul_sum] at a;have u:=a.trans (mul_le_mul_of_nonneg_left b d.le);have c:=Nat.mul_le_mul_left (8*F.order) F.derivative_cap;have ha:8*F.order=2^(F.j+3):=by unfold NativeRootLevel.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[ha];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.denominator,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c;rw[e,<- Nat.mul_assoc];exact c.trans (Nat.add_le_add_left w _)
 have i:8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only[u,i]
def uik (p:Mix)(r:Rate)(h:ℤ)(l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m -> h∣τ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
def ulU:Rate:=⟨6291243,3002490,3936928,1003588,56791,283376,224671⟩
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaEven65
section UnitBetaOrders66
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ
set_option maxHeartbeats 1200000
lemma Site.uuO {l:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 l a H ρ τ y t φ i m) :
    4*a<=8*a+20*ρ-8*τ+4*H-4*y \/
    a+16*τ+3*H<=8*a+20*ρ-8*τ+3*y \/
    3*a+32*τ<=8*a+20*ρ-8*τ+5*y:=by obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1;have wr:=B.middle_wronskian_contact;have b:=B.wronskian_order;rcases B.minimum_alternative with c|c|c;{left;omega};{right;left;omega};{right;right;omega}
lemma Site.uAeF {l:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 l a H ρ τ y t φ i m) :
    τ=4 -> 8*a+20*ρ-8*τ=4 -> a=2 -> H=2 -> False:=by intro d hd ha hh;obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1;have e:=B.source_unit_at_denominator_root (by omega);have wr:=B.middle_wronskian_contact;have b:=B.wronskian_order;have al:=B.minimum_alternative;have c:=B.leading_parity (by omega);omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaOrders66
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def Pole65 (a ρ τ:ℤ):Prop:=20*(-ρ)<=7*a+16*τ+20
lemma clip68 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}(s:Site k l a H ρ τ y t φ i m)(o:3<=l/\l<=4)(big:32<=τ)(b:D=8*a+20*ρ-8*τ)(y0:0<=y)(f:y<=1)(j:a<=D\/4*a<=D+4*H+16)(g:Pole65 a ρ τ) :
 (a<=D \/ 4*a<=D+12*y \/ 4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ /\ a<=D+24*τ+20) \/ (492<=D/\2*a<=5*D+100)):=by by_cases e:a<=D;{exact Or.inl e};by_cases h:4*a<=D+12*y;{exact Or.inr (Or.inl h)};have d:=s.ha;have n:=s.intt;have c:=(s.law64 (by omega) (by omega)).cap (by omega) (by clear*-d e h big b f;omega) (by clear*-j e d h big b f;omega) (by omega);unfold ufA at c;unfold Pole65 at g;clear*-g c b n y0 f big d;omega
lemma uAAb {l:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 2 l a H ρ τ y t φ i m)(g:4∣τ)(c:8*a+20*ρ-8*τ=12) :
 (τ=0 /\ y=0 /\ a<=12) \/ (4<=τ /\ y=1 /\ a<=H+2):=by
 have e:=s.node (by decide)
 have ht:=s.ht
 by_cases b:τ=0
 .left
  have h:=(s.d rfl).2.1;exact ⟨b,e.trans (if_neg (by omega)),by clear*-c h b;omega⟩
 right
 have f:4<=τ:=by clear*-ht g b;omega
 have h:=s.umi (by omega)
 have ha:=s.ha;have j:=s.mid (by decide)
 refine ⟨f,e.trans (if_pos (by omega)),?_⟩
 clear*-ha j h f c;omega
