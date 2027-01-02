import ProximityPrize.SubmissionBinaryLower.OuterForce72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open ubw uf8
structure Gate (f:P)(h:B)(H:ℕ):Prop where
 hn:h≠0
 ht:amH h H
 all:∀ y,h∣cf f 1 y
 top:h=1\/head f≠0
def aq7(a:B)(z:K):=a.map (evalRingHom z)
structure a5V {I:Type*}(x:I->K)(f:P)(h:B)(z:K):Prop where
 hn:aq7 h z≠0
 degree:(aq7 h z).natDegree=h.natDegree
 alW:IsCoprime (aq7 h z) (aq7 (head f) z)
 FU:∀ i,IsCoprime (aq7 h z) (X-C (x i))
def eqj(z:K)(p:A):P→+*A:=
 (evalRingHom p.derivative).comp ((mapRingHom (evalRingHom p)).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z)))))
lemma hEO(z:K)(p:A)(a:B):eqj z p (C (C a))=aq7 a z:=by
 simp[eqj,aq7]
def iId(w W s q T:ℕ):(aCU w W s q T->K)→ₗ[K]P where
 toFun:=source q T
 map_add':=cbY
 map_smul' b u:=by rw[cMh,Algebra.smul_def];rfl
def filterMap(f:P)(n:ℕ):P→ₗ[K]P:=by
 classical
 exact if hf:bjg f then jbD f hf n else 0
def cuI(f:P)(h:B)(w W s q T H b M N J:ℕ):
 (aCU w W s q T->K)→ₗ[K]Batch h s b M N H:=
 (batch h s b M N H).comp ((filterMap f (J-4)).comp (iId w W s q T))
lemma fNF{f g:P}{h:B}{b n:ℕ}(z:K)(p:A)
 (j:∀r y,h^(2*b)∣cf (reduce f n g) r y)
 (k:IsCoprime (aq7 h z) (aq7 (head f) z))(a:evalContact (ubu f z) p=0):
 aq7 h z^(2*b)∣evalContact (ubu g z) p:=by
 let l:=eqj z p
 have e:l f=0:=a
 have d:C (C (h^(2*b)))∣reduce f n g:=by
  rw[C_dvd_iff_dvd_coeff];intro r;rw[C_dvd_iff_dvd_coeff];exact j r
 obtain⟨u,hu⟩:=fOS f g n
 have t:=congrArg l hu
 rw[map_add,map_mul,map_pow,map_mul,e,zero_mul] at t
 have c:=map_dvd l d
 rw[show l (C (C (h^(2*b))))=aq7 _ _ from hEO ..,aq7,Polynomial.map_pow] at c
 rw[show l (C (C (head f)))=aq7 _ _ from hEO ..] at t
 apply(k.pow (m:=2*b) (n:=n)).dvd_of_dvd_mul_left
 exact(dvd_add_right c).mp (t.symm ▸ dvd_zero _)
lemma mge{I:Type*} [Fintype I](x:I↪K)(p:A)(n:I->ℕ)
  (d: ∀ i,(X-C (x i))^(n i)∣p){f:P}{h:B}{z:K}{b:ℕ}
  (a:a5V x f h z)(j:aq7 h z^(2*b)∣p)
  (c:p.natDegree<2*b*h.natDegree+∑ i,n i):p=0:=by
 obtain⟨g,rfl⟩:=j
 by_cases e:g=0
 ·rw[e,mul_zero]
 rw[natDegree_mul (pow_ne_zero _ a.hn) e,natDegree_pow,a.degree] at c
 have k:g=0:=ueP.cNe x _ n
  (fun i=>((a.FU i).symm.pow).dvd_of_dvd_mul_left (d i)) (by omega)
 exact(e k).elim
open KW
structure aI3 (f g:P)(h:B)(b:ℕ):Prop where
 lift:∀ z:K,IsCoprime (aq7 h z) (aq7 (head f) z)->∀ p:A,evalContact (ubu f z) p=0 ->
  aq7 h z^(2*b)∣evalContact (ubu g z) p
lemma paid{f:P}{h:B}{w W s q T H b M N J D:ℕ}
 (C:0<w)(l:5<=J)
 (x:f.natDegree=1)(o:contactDeriv f=0)(cap:∀i,(f.coeff i).natDegree<=5)
 (m:(f.coeff 1).natDegree=4)(ht:mixed q f<=H)
 (g:wdeg w f<=D+5*w)(a:Gate f h H)
 (E:W+(J-4)*D<2*M)(G:T+(J-4)*H<N)
 (u:aCU w W s q T->K)(I:totalDegree (source q T u)<=J)
 (c:cuI f h w W s q T H b M N J u=0):
 aI3 f (source q T u) h b:=by
 constructor;intro z t p v
 rcases a.top with e|e
 ·simp[e,aq7]
 have k:bjg f:=⟨o,x.le,e,fun i j l=>coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt l),m.le⟩
 have n:Cap (source q T u) (J-4+4):=by
  intro r y L
  exact(upw.mp I) r y (by omega)
 have d:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold cuI filterMap at c
  rw[dif_pos k] at c
  exact c
 obtain⟨inv,sl,fw,fm⟩:=unI C u
 exact fNF z p (fQy k (dC7 g ht) (dC7 fw fm) a.ht a.all sl n inv E G d) t v
