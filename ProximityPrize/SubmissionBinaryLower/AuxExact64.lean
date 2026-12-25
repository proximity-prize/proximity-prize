import ProximityPrize.SubmissionBinaryLower.AuxTransfer63
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
variable {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {x:L} {f h H:L[X][X]}

/-- If the fifth order condition fails, avoid the finitely many tangent
directions on the exceptional divisor. The resulting section detects the
order of the original polynomial. -/
theorem slopeExact64 (bad:¬OrdinaryOrder (f.comp (C (C x)+X)) 5):
 ∃T:L[X],T.eval 0=x∧¬X^5∣f.eval T:=by
 let B:=f.comp (C (C x)+X)
 have nz:B≠0:=by
  intro h
  apply bad
  change OrdinaryOrder B 5
  rw[h]
  intro i j _
  simp
 obtain ⟨m,ord,strict⟩:=ordinaryOrder_exists B nz
 have small:m<5:=by
  by_contra! large
  exact bad (ordinaryOrder_mono B large ord)
 obtain ⟨V,eq⟩:=blow_divisible B m ord
 have vn:=reduced_nonzero_of_exact B V m ord strict eq
 obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset (residue V).roots.toFinset
 have vu:(residue V).eval u≠0:=fun h=>hu (Multiset.mem_toFinset.mpr ((mem_roots vn).mpr h))
 refine ⟨C x+X*C u,by simp,?_⟩
 have ev:(blow B).eval (C u)=f.eval (C x+X*C u):=by
  simp only [blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,B,eval_add]
 intro h
 rw[←ev,eq,eval_mul,eval_pow,eval_C] at h
 have v:X^(m+1)∣X^m*V.eval (C u):=(pow_dvd_pow _ small).trans h
 rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff,
    coeff_zero_eq_eval_zero,eval_residue,eval_C] at v
 exact vu v

theorem exactTrial64 (fd:f.natDegree≤5) (hd:H.natDegree=4)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (fac:h=C (X^1)*H)
 (q:¬OrdinaryOrder (f.comp (C (C x)+X)) 5∨¬OrdinaryOrder (h.comp (C (C x)+X)) 5):
 Trial f 5 P Q p 4∨Trial H 4 P Q p 3:=by
 rcases q with q|q
 ·obtain ⟨T,te,no⟩:=slopeExact64 q
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have td:(f.eval T).rootMultiplicity 0≤4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(f.eval T).rootMultiplicity 0 by omega)
  exact .inl (.inr ⟨T,by rwa [form_one _ _ _ fd],by rwa [form_one _ _ _ fd],fun i=>by rw[te,hit]⟩)
 obtain ⟨T,te,no⟩:=slopeExact64 q
 right
 apply makeTrial hd hit
 refine ⟨T,te,?_⟩
 intro dv
 apply no
 rw[fac,eval_mul,eval_C,show (5:ℕ)=1+(3+1) by decide,pow_add]
 exact mul_dvd_mul dvd_rfl dv
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
