import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7 umc BCHKSSubstitutionVanish uht
namespace Graph
variable {ι:Type}{q d:ℕ}(g:Graph K q d)
theorem powers80(A B:K[X])(J k W top:ℕ)(Q:BiPoly (Polynomial K))
 (ha:A.natDegree<=780000)(hb:B.natDegree<=1831000)(wj:W<=24600000000)(jj:J<=21670)
 (wc:∀i,(Q.coeff i).natDegree<=W-1048575*i)(zc:∀i l,((Q.coeff i).coeff l).natDegree<=top):
 (uqF A B J k Q).natDegree<=42999999999 /\
  ∀i,((uqF A B J k Q).coeff i).natDegree<=top:=by
 change (∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).natDegree<=_ /\
  ∀l,((∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).coeff l).natDegree<=_
 constructor
 ·apply natDegree_sum_le_of_forall_le
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  refine natDegree_mul_le.trans ((Nat.add_le_add (wc i) natDegree_map_le).trans ?_)
  unfold u3R
  refine(Nat.add_le_add_left (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (le_refl _))) _).trans ?_
  rw[natDegree_natCast,natDegree_pow,natDegree_pow]
  have h1:=Nat.mul_le_mul_left (i-k) hb
  have h2:=Nat.mul_le_mul_left (J-i) ha
  have ih:1048575*i<=24600000000:=by omega
  omega
 intro l
 rw[udi]
 apply natDegree_sum_le_of_forall_le
 intro i _
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro ab _
 rw[coeff_map]
 exact(natDegree_mul_C_le _ _).trans (zc _ _)
abbrev Tail80(q d n77:ℕ):=Fin (n77)×Fin (2*n77+1)×Fin q×Fin (43000000000+430140000*d)
theorem lift80(n77:ℕ)(A B:K[X])(J p W top:ℕ)(Q:BiPoly (Polynomial K))
 (ha:A.natDegree<=780000)(hb:B.natDegree<=1831000)(wj:W<=24600000000)(jj:J<=21670)
 (wc:∀i,(Q.coeff i).natDegree<=W-1048575*i)(zc:∀i l,((Q.coeff i).coeff l).natDegree<=top)
 (tt:top<=q*430140000)(pp:p+(2*n77)<=430140000)
 (ld:36<=d)(sz:7000000000<=g.S.card)
 (all:∀z∈g.S,∀i,g.r z^p∣(specialize Q z).coeff i)
 (test:g.pack73 (n77) 430140000 p (43000000000+430140000*d) (uqF A B J) Q=0):
 ∀k<(2*n77),∀z∈g.S,g.r z^(p+((2*n77)-k))∣(uqF A B J k Q).map (evalRingHom z):=by
 intro k hk
 obtain⟨pm,zm⟩:=powers80 A B J k W top Q ha hb wj jj wc zc
 have size:d+2*(42999999999+430140000*d)<g.S.card*d:=by
  have:=Nat.mul_le_mul_right d sz
  omega
 have loop (l:ℕ)(hl:l<=(2*n77)-k):∀z∈g.S,g.r z^(p+l)∣(uqF A B J k Q).map (evalRingHom z):=by
  induction l with
  | zero=>exact fun z hz=>uAel A B _ J k p Q z (all z hz)
  | succ l ih=>
   refine g.jet_lift 430140000 (p+l) 42999999999 (uqF A B J k Q) (fun i=>(zm i).trans tt) pm size (by omega) (ih (by omega)) ?_
   intro u hu
   ext i
   by_cases hi:i<43000000000+430140000*d
   ·rw[coeff_zero]
    exact g.uCQ1 (n77) 430140000 p (43000000000+430140000*d) (uqF A B J) Q test k l u i hk hl hu hi
   rw[coeff_zero]
   apply coeff_eq_zero_of_natDegree_lt
   apply(g.jet_degree 430140000 (p+l) u 42999999999 (uqF A B J k Q) pm).trans_lt
   have:=Nat.mul_le_mul_right d (Nat.sub_le 430140000 (p+l))
   omega
 exact loop ((2*n77)-k) le_rfl
def Credit80(n77:ℕ)(A:K[X])(F:ContactPoly (Polynomial K))(x:ι↪K)
  (P:K->K[X])(t:K[X])(a:ℕ)(bonus:K→ℕ):Prop:=
 ∃N H:K[X],N.natDegree<=1831000/\H.natDegree<=780000/\
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)) /\
  IsCoprime (g.r z) t/\(∀i,IsCoprime (Polynomial.X-C (x i)) (g.r z)) /\
  g.r z=b*e/\b∣P z-μ/\IsCoprime (g.r z) h/\((ubu F z).coeff 1).eval (P z)=b^4*h /\
  (IsCoprime b e/\IsCoprime e H/\e∣H*P z-N/\
  bonus z<=a*d+(4*a+(2*n77))*e.natDegree\/bonus z<=a*d+4*a*e.natDegree)
theorem jet80[Fintype K](n77:ℕ)(D s a J w W top h:ℕ)(bonus:K→ℕ)(A:K[X])(n:ℕ→ℕ)
  (x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (dt:top+q*J<=q*D)(nz:A≠0)
  (room:∀k ≤ J,A.natDegree+(h-k)*U.card+n k<=Fintype.card K)
  (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d)(hd:5*a+(2*n77)<=D)
  (capacity:∀k ≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (fd:F.natDegree<=1)(df:contactDeriv F=0)(even:s%2=0)(al:a<=s)
  (pa:g.Credit80 n77 A F x P t a bonus)
  (hw:w=1048575)(dj:D=430140000)(wj:W<=24600000000)(jj:J<=21670)(ld:36<=d)(sz:7000000000<=g.S.card):
  Travel (rows s a J q n ⊕ Tail80 q d n77) F x y U g.S P t s J w W top h bonus:=by
 subst w D
 obtain⟨N,H,hn,hh,pass⟩:=pa
 obtain⟨T,law⟩:=g.gate 430140000 s a J 1048575 W top h A n x y U yd dt nz room size (by omega) capacity
 obtain⟨R,split⟩:=pair71 T (g.pack73 (n77) 430140000 (5*a) (43000000000+430140000*d) (uqF H N J))
 refine⟨R,?_⟩
 intro G gd dg Q eq deg zc wc ord test z hz onF
 obtain⟨base,added⟩:=split Q test
 have all:=law F G fd gd df dg even (fun i hi=>by
  obtain⟨μ,_,_,_,p,_⟩:=pass i hi
  exact⟨μ,p⟩) Q eq deg zc wc ord base
 have bump:=g.lift80 n77 H N J (5*a) W top Q hh hn wj jj wc zc (by omega) hd ld sz all added
 obtain⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,budget⟩:=pass z hz
 have en:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have re:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 rcases budget with ⟨cb,ce,hit,bon⟩|bon
 case inr=>
  refine⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
   ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
   fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
  ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
   have rd:(g.r z).natDegree=d:=g.rd z hz
   rwa [rd]
  ·have ew:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
    (natDegree_map_le.trans gd) onF
   rw[eh] at ew
   have start:=all z hz
   simp only[eq,spec_res] at start
   exact(p.cone (ubu G z) s).boost a al start (P z) b e h' _ br bp ch ew
 have tail:=uAvK H N (P z) (g.r z) e J (5*a) (2*n77) Q z deg re ce hit (all z hz)
  (fun k hk=>bump k hk z hz)
 refine⟨g.r z^a*e^(4*a+(2*n77)),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z hz
  rwa [rd]
 ·have ew:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) onF
  rw[eh] at ew
  rw[eq,spec_res,ew] at tail
  have start:=all z hz
  simp only[eq,spec_res] at start
  exact uAeT _ _ _ _ _ a s (2*n77) br ch cb ((p.cone (ubu G z) s).boost a al start (P z) b e h' _ br bp ch ew) tail
end Graph
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitRowShape68
