import ProximityPrize.SubmissionBinaryLower.ExteriorShort63
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5600

namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]

/- The witness in Detailed existentially binds the embedding. Reconstruct the
   split using the supplied embedding of the native locator, preserving J, e
   and the degree of U. -/
theorem off_mass63 (η:BF64 →+* F) (M B J:F[X]) (μ:F)
    (eq:M=linear η low6+(linear η high6)^(2^8)) (nn:μ≠0)
    (id:J=M*B.derivative+C μ*B)
    {η₀:BF64 →+* F} {S₀:Source F} {p₀ g:F[X]} (f₀:Split60 S₀ η₀ p₀)
    (gn:g≠0) (hj:J=g*S₀.J^(2^8)) (hd:B.derivative=g*S₀.e^(2^8))
    (dy:S₀.U.natDegree+g.natDegree=B.natDegree)
    (order:∀ x:F,M.eval x≠0 → B.eval x=0 → B.derivative≠0 →
      J.rootMultiplicity x=B.derivative.rootMultiplicity x → 4≤B.derivative.rootMultiplicity x):
    ∃ away:Finset F,2*S₀.U.natDegree≤4550+3*away.card ∧
      ∀ x∈away,M.eval x≠0 ∧ 5≤B.rootMultiplicity x:=by
 obtain ⟨S,p,f,js,es,us⟩:=make_split60 η S₀.J S₀.e M f₀.jn f₀.en f₀.red f₀.jd eq
 have src:S.U*g=C μ*B:=by
  rw[us]
  rw[hj,hd] at id
  linear_combination id+M*(g*S₀.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have degs:=congrArg natDegree src
 rw[natDegree_mul f.un gn,natDegree_C_mul nn] at degs
 let T:=S.U.roots.toFinset
 let away:=T.filter fun x=>S.J.eval x≠0
 have nt:T.card=S.U.natDegree:=by
  rw[show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup
    (nodup_roots (Narrow62.sep62 η f)),IsAlgClosed.card_roots_eq_natDegree]
 have zero (x:F) (mem:x∈T):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp mem)
 have unit (x:F) (mem:x∈T):S.e.eval x≠0:=by
  intro e
  obtain ⟨c,d,cd⟩:=f.redU
  have e0:=congrArg (eval x) cd
  rw[f.len,eval_add,eval_mul,eval_mul,zero x mem,eval_pow,e,zero_pow (by decide),
    mul_zero,mul_zero,zero_add,eval_one] at e0
  exact zero_ne_one e0
 have joint:Joint S (T \ away):=by
  intro x hx
  obtain ⟨tx,out⟩:=Finset.mem_sdiff.mp hx
  refine ⟨?_,zero x tx,unit x tx⟩
  by_contra ne
  exact out (Finset.mem_filter.mpr ⟨tx,ne⟩)
 have cut:=Narrow62.finish_joint62 η f joint
 have cover:T⊆(T \ away) ∪ away:=by
  intro x hx
  by_cases yes:x∈away
  ·exact Finset.mem_union_right _ yes
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,yes⟩)
 have size:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
 refine ⟨away,by clear * - nt size cut degs dy;omega,?_⟩
 intro x hx
 obtain ⟨tx,jx⟩:=Finset.mem_filter.mp hx
 have ux:=zero x tx
 have ex:=unit x tx
 rw[js] at jx
 rw[es] at ex
 have out:M.eval x≠0:=by
  intro z
  rw[us,eval_add,eval_mul,z,zero_mul,zero_add,eval_pow] at ux
  exact pow_ne_zero _ jx ux
 have bx:B.eval x=0:=by
  have v:=congrArg (eval x) src
  rw[eval_mul,ux,zero_mul,eval_mul,eval_C] at v
  exact (mul_eq_zero.mp v.symm).resolve_left nn
 have dn:B.derivative≠0:=by rw[hd];exact mul_ne_zero gn (pow_ne_zero _ f₀.en)
 have dj:J.rootMultiplicity x=g.rootMultiplicity x:=by
  have z:(S₀.J^(2^8)).eval x≠0:=by rw[eval_pow];exact pow_ne_zero _ jx
  rw[hj,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ f₀.jn)),rootMultiplicity_eq_zero z,add_zero]
 have dd:B.derivative.rootMultiplicity x=g.rootMultiplicity x:=by
  have z:(S₀.e^(2^8)).eval x≠0:=by rw[eval_pow];exact pow_ne_zero _ ex
  rw[hd,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ f₀.en)),rootMultiplicity_eq_zero z,add_zero]
 have large:=order x out bx dn (dj.trans dd.symm)
 have pos:0<S.U.rootMultiplicity x:=(rootMultiplicity_pos f.un).mpr ux
 have bn:B≠0:=by intro z;apply dn;rw[z,derivative_zero]
 have val:=congrArg (fun q:F[X]=>q.rootMultiplicity x) src
 rw[rootMultiplicity_mul (mul_ne_zero f.un gn),
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr nn) bn),
    rootMultiplicity_eq_zero (show (C μ:F[X]).eval x≠0 by rw[eval_C];exact nn)] at val
 exact ⟨out,by clear * - val pos large dd;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
