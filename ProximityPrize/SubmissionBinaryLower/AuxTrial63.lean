import ProximityPrize.SubmissionBinaryLower.FlexLowZero60
import ProximityPrize.SubmissionBinaryLower.AuxTransfer63
set_option linter.all false

set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}

/-- Two evaluations away from the marked value would force ordinary order
at least three. The linear coefficient already vanishes to order two. -/
theorem testTwo63 {F:BiPoly L} (low:X^2∣F.coeff 1)
 (bad:¬B6407Prefix.OrdinaryOrder F 3) :
 ¬X^3∣F.eval 0 ∨ ¬X^3∣F.eval X:=by
 by_contra! z
 have zz:X^3∣F.coeff 0:=by simpa [coeff_zero_eq_eval_zero] using z.1
 have aux (p:BiPoly L):p.divX.eval X * X+p.coeff 0=p.eval X:=by
  simpa only[eval_add,eval_C,eval_mul,eval_X] using congrArg (fun b:BiPoly L=>b.eval X) (divX_mul_X_add p)
 have eq:F.eval X=F.divX.divX.divX.eval X * X^3+F.coeff 2*X^2+F.coeff 1*X+F.coeff 0:=by
  rw[←aux F,←aux F.divX,←aux F.divX.divX]
  norm_num only[coeff_divX]
  ring
 have box:=z.2
 rw[eq] at box
 have one:X^3∣F.coeff 1*X:=by
  rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul low dvd_rfl
 have tj:X^3∣F.coeff 2*X^2:=by
  exact (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_add_left one).mp ((dvd_add_left zz).mp box))
 rw[show (3:ℕ)=1+2 by decide,pow_add] at tj
 have tl:X^1∣F.coeff 2:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp tj
 apply bad
 intro i j e
 have j2:j≤2:=by omega
 interval_cases j
 ·exact X_pow_dvd_iff.mp zz i (by omega)
 ·exact X_pow_dvd_iff.mp low i (by omega)
 ·exact X_pow_dvd_iff.mp tl i (by omega)

theorem trialTwo63 (fd:f.natDegree≤5)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (bad:¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 3)
 (fc:X^2∣(f.comp (C (C x)+X)).coeff 1):Trial f 5 P Q p 2:=by
 have choose:∃T:L[X],T.eval 0=x∧¬X^3∣f.eval T:=by
  rcases testTwo63 fc bad with l|r
  ·refine ⟨C x,eval_C,?_⟩
   simpa only[eval_comp,eval_add,eval_C,eval_X,add_zero] using l
  refine ⟨C x+X,by simp,?_⟩
  simpa only[eval_comp,eval_add,eval_C,eval_X] using r
 obtain ⟨T,te,no⟩:=choose
 right
 refine ⟨T,?_,?_,by rw[te];exact hit⟩
 ·rw[form_one _ _ _ fd]
  intro h;exact no (h ▸ dvd_zero _)
 rw[form_one _ _ _ fd]
 have nn:f.eval T≠0:=by intro h;exact no (h ▸ dvd_zero _)
 by_contra! h
 apply no
 simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 3≤(f.eval T).rootMultiplicity 0 by omega)

theorem lowProjected63 [Infinite L] (r:Repair h B e P Q a p w 0 0 0)
 (sh:shared53 P Q p) (fd:f.natDegree≤5)
 (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)) (tr:Trial f 5 P Q p 2):
 lowScope60 h B e P Q a p 0≤lowBase60 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have data:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 have q:=data.dual63 pm sh.fan r.trial fd pay tr (etaFlex60 e) (zFlex60 e/Fintype.card I)
  (by unfold etaFlex60;split<;>norm_num)
 have fee:3*(etaFlex60 e)^2*((1:ℝ)/2)+6*etaFlex60 e*2≤lowBase60 e:=by
  unfold etaFlex60 lowBase60;split_ifs<;>norm_num
 norm_num[lowScope60] at q ⊢
 linarith only[q,fee]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
