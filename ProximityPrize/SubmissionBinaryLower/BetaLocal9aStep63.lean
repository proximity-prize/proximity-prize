import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
set_option Elab.async false
set_option linter.all false
section UnitBetaEven65
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open Polynomial lY ubQ BetaKernel.aBJ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
def BG(h u:ℤ):=if u=2*h then u else if h=2/\u=8 then u else max 0 (u-h)
lemma hU6{D:kA}{S:pX D}{p q r:Fld[X]}
  {data:alJ S p q r}(F:aqF data)(s:Finset L):
  8*(∑ x∈s,BG F.order (agn data x)) <=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have k (p:Fld[X])(pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have l:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=cNf (F.d0.map jK) (F.e0.map jK)
   (k _ F.d_nonzero) (k _ F.e_nonzero) (by rw[l];exact k _ F.derivative_nonzero) s
 rw[l,natDegree_map_eq_of_injective (jK).injective] at b
 have d:(0:ℤ)<F.order:=by exact_mod_cast F.bZK
 have f (x:L)(_:x∈s):
   BG F.order (agn data x) <=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.epM]
  generalize (F.d0.map jK).rootMultiplicity x=n
  unfold BG
  split_ifs with e v
  · have h:(n:ℤ)=2:=mul_left_cancel₀ d.ne' (e.trans (mul_comm _ _))
    rw[h];norm_num
  · have h:(n:ℤ)=4:=by
      obtain⟨h₂,h₈⟩:=v
      rw[h₂] at h₈
      omega
    rw[h,v.1];norm_num
  refine max_le (mul_nonneg d.le (by omega)) ?_
  rw[<- mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by omega) d.le
 have a:=Finset.sum_le_sum f
 rw[<-Finset.mul_sum] at a
 have u:=a.trans (mul_le_mul_of_nonneg_left b d.le)
 have c:=Nat.mul_le_mul_left (8*F.order) F.derivative_cap
 have o:8*F.order=2^(F.j+3):=by unfold aqF.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[o];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.denominator,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c
  rw[e,<- Nat.mul_assoc]
  exact c.trans (Nat.add_le_add_left w _)
 have m:8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only[u,m]
def uik(p:KP)(r:tK)(h:ℤ)(l:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+r.node k+(r.i*i+r.m*m)
def ulU:tK:=⟨6291243,3002490,3936928,1003588,56791,283376,224671⟩
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaEven65
section UnitBetaOrders66
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ
set_option maxHeartbeats 1200000
lemma Site.uuO{l:ℕ}{a H ρ τ y t φ i m:ℤ}
  (s:Site 4 l a H ρ τ y t φ i m):
  4*a<=8*a+20*ρ-8*τ+4*H-4*y \/
  a+16*τ+3*H<=8*a+20*ρ-8*τ+3*y \/
  3*a+32*τ<=8*a+20*ρ-8*τ+5*y:=by
 obtain⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
 have d:=B.middle_wronskian_contact
 have b:=B.wronskian_order
 rcases B.minimum_alternative with c|c|c
 ·left;omega
 ·right;left;omega
 ·right;right;omega
lemma Site.fqY{l:ℕ}{a H ρ τ y t φ i m:ℤ}
  (s:Site 4 l a H ρ τ y t φ i m):
  τ=4->8*a+20*ρ-8*τ=4->a=2->H=2->False:=by
 intro h e d f
 obtain⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
 have j:=B.source_unit_at_denominator_root (by omega)
 have k:=B.middle_wronskian_contact
 have c:=B.wronskian_order
 have b:=B.minimum_alternative
 have g:=B.leading_parity (by omega)
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaOrders66
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def cel(a ρ τ:ℤ):Prop:=20*(-ρ)<=7*a+16*τ+20
lemma i5T{k l:ℕ}{a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(o:3<=l/\l<=4)(EV:32<=τ)
 (d:D=8*a+20*ρ-8*τ)(y0:0<=y)(j:y<=1)
 (f:a<=D\/4*a<=D+4*H+16)
 (b:cel a ρ τ):
 (a<=D\/4*a<=D+12*y\/4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ /\ a<=D+24*τ+20)\/(492<=D/\2*a<=5*D+100)):=by
 by_cases g:a<=D
 ·exact Or.inl g
 by_cases h:4*a<=D+12*y
 ·exact Or.inr (Or.inl h)
 have e:=s.ha
 have n:=s.intt
 have c:=(s.aoP (by omega) (by omega)).cap (by omega)
   (by clear*-e g h EV d j;omega)
   (by clear*-f g e h EV d j;omega) (by omega)
 unfold Sk at c
 unfold cel at b
 clear*-b c d n y0 j EV e
 omega
lemma dgM{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(g:4∣τ)
 (c:8*a+20*ρ-8*τ=12):
 (τ=0/\y=0/\a<=12)\/(4<=τ /\ y=1/\a<=H+2):=by
 have e:=s.node (by decide)
 have ht:=s.ht
 by_cases b:τ=0
 ·left
  have h:=(s.d rfl).2.1
  exact⟨b,e.trans (if_neg (by omega)),by clear*-c h b;omega⟩
 right
 have f:4<=τ:=by clear*-ht g b;omega
 have h:=s.umi (by omega)
 have ha:=s.ha
 have j:=s.mid (by decide)
 refine⟨f,e.trans (if_pos (by omega)),?_⟩
 clear*-ha j h f c
 omega
