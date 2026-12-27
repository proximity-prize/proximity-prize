import ProximityPrize.SubmissionBinaryLower.ShiftLayer70
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Shift73
open B6444Field Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7

private theorem clearLead {e v:F[X]} (en:e≠0) (b:ℕ) (le:v.natDegree≤e.natDegree+b+1):
 ∃z:F,(v+C z*(Polynomial.X^(b+1)*e)).natDegree≤e.natDegree+b:=by
 let q:=Polynomial.X^(b+1)*e
 have dq:q.natDegree=e.natDegree+b+1:=by
  unfold q;rw[natDegree_mul (pow_ne_zero _ X_ne_zero) en,natDegree_X_pow];omega
 let z:= -v.coeff (e.natDegree+b+1)/q.leadingCoeff
 refine ⟨z,?_⟩
 change (v+C z*q).natDegree≤_
 have ub:(v+C z*q).natDegree≤e.natDegree+b+1:=
  (natDegree_add_le _ _).trans (max_le le ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:(v+C z*q).natDegree=e.natDegree+b+1:=by omega
 have n:v+C z*q≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(v+C z*q).coeff (v+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
 rw[eq,coeff_add,coeff_C_mul,show q.coeff (e.natDegree+b+1)=q.leadingCoeff by rw[←dq];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr qn),add_neg_cancel]

private def form (a b c:F):F[X]:=C a*Polynomial.X^4+C b*Polynomial.X^2+C c*Polynomial.X
private theorem fdeg (a b c:F):(form a b c).natDegree≤4:=by
 unfold form
 refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
 all_goals apply (natDegree_C_mul_le _ _).trans;simp
private theorem feval (a b c:F) (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R):
 (form a b c).eval₂ σ (x+y)=(form a b c).eval₂ σ x+(form a b c).eval₂ σ y:=by
 simp only [form,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
 rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow _ _ 2,add_pow_char _ _ 2]
 ring
private theorem fee (a b c:F) (k:ℕ) (hk:k=0∨k=4∨k=8):
 ∃ Q:F[X][X],Q.natDegree≤k ∧
  ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R),
    (Polynomial.X^k*form a b c).eval₂ σ (x+y)=(Polynomial.X^k*form a b c).eval₂ σ x+see σ x y Q:=by
 rcases hk with rfl|hk
 ·refine ⟨C (form a b c),by rw[natDegree_C],?_⟩
  intro R _ _ σ x y
  rw[pow_zero,one_mul,see_eval,feval]
 let L:=form a b c
 refine ⟨Polynomial.X^k*C L + C (Polynomial.X^k)*here L + C (Polynomial.X^k*L),?_,?_⟩
 ·refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  ·exact natDegree_mul_le.trans (by rw[natDegree_X_pow,natDegree_C,add_zero])
  ·apply (natDegree_C_mul_le _ _).trans
   exact (here_deg L).trans ((fdeg _ _ _).trans (by omega))
  ·rw[natDegree_C];omega
 intro R _ _ σ x y
 obtain ⟨i,hi⟩:∃i:ℕ,k=2^i:=by rcases hk with rfl|rfl;exact ⟨2,rfl⟩;exact ⟨3,rfl⟩
 unfold L
 simp only [map_pow,map_add,map_mul,see_X,see_eval,see_here,eval₂_mul,eval₂_pow,eval₂_X]
 rw[hi,add_pow_char_pow _ _ 2,feval]
 ring
theorem split (f:Frame S 512 4096 Hi Lo p)
 (k:ℕ) (hk:k=0∨k=4∨k=8) (dp:p.natDegree=S.e.natDegree+k+4) :
 (∃z:F,(p+C z*(Polynomial.X^(k+4)*S.e)).natDegree=S.e.natDegree+k+3) ∨
 (∃T:F[X],T.natDegree≤15 ∧ Packed S 1 0 (S.e.natDegree+k) (Hi+T)):=by
 obtain ⟨a,ha⟩:=clearLead (v:=p) f.en (k+3) (by omega)
 by_cases h:(p+C a*(Polynomial.X^(k+4)*S.e)).natDegree=S.e.natDegree+k+3
 ·exact .inl ⟨a,h⟩
 right
 have ha':(p+C a*(Polynomial.X^(k+4)*S.e)).natDegree≤S.e.natDegree+k+2:=by
  change (p+C a*(Polynomial.X^(k+4)*S.e)).natDegree≤S.e.natDegree+(k+3) at ha
  omega
 obtain ⟨b,hb⟩:=clearLead (v:=p+C a*(Polynomial.X^(k+4)*S.e)) f.en (k+1) (by omega)
 obtain ⟨c,hc⟩:=clearLead (v:=p+C a*(Polynomial.X^(k+4)*S.e)+C b*(Polynomial.X^(k+2)*S.e)) f.en k (by omega)
 let T:=Polynomial.X^k*form a b c
 have dc:(p+T*S.e).natDegree≤S.e.natDegree+k:=by
  rw[show p+T*S.e=p+C a*(Polynomial.X^(k+4)*S.e)+C b*(Polynomial.X^(k+2)*S.e)+C c*(Polynomial.X^(k+1)*S.e) by unfold T form;rw[pow_add,pow_add,pow_add];ring]
  exact hc
 obtain ⟨Q,dq,hq⟩:=fee a b c k hk
 let h:=Hi
 refine ⟨T,?_,here S.e*(C h+Q)+here (p+T*S.e),?_,?_⟩
 ·apply natDegree_mul_le.trans
  rw[natDegree_X_pow]
  have:=fdeg a b c
  omega
 ·refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add (here_deg _) ?_)) ((here_deg _).trans dc))
  exact (natDegree_add_le _ _).trans (max_le (by rw[natDegree_C];omega) dq)
 intro R _ _ σ x y nil hJ hU he
 rw[f.ej,eval₂_add,eval₂_mul] at hJ
 simp only [pow_one,pow_zero,one_mul,map_add,map_mul,see_here,see_eval,eval₂_add,eval₂_mul]
 change S.e.eval₂ σ x*((Hi).eval₂ σ (x+y)+T.eval₂ σ (x+y))=_
 have qt:T.eval₂ σ (x+y)=T.eval₂ σ x+see σ x y Q:=hq R σ x y
 rw[f.high R σ x y,qt]
 unfold h
 linear_combination hJ - (p.eval₂ σ x)*CharTwo.two_eq_zero (R:=R)
