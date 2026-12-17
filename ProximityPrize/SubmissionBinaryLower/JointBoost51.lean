import ProximityPrize.SubmissionBinaryLower.JointPade51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

def Many51 (S:Source K):Prop:=
  ∃ roots51:Finset L,roots51.card=S.U.natDegree ∧ ∀x∈roots51,(S.U.map jK).eval x=0

variable {S:Source K} {k M B:ℕ}
private theorem force51 (many:Many51 S) (w:Witness S M) (gap:M+k<S.U.natDegree)
    {a:K[X]} (bd:a.natDegree≤k) (z:∀x:L,(S.U.map jK).eval x=0 →
      (S.J.map jK).eval x*(a.map jK).eval x=0) : a=0:=by
  by_contra ne
  have an := (Polynomial.map_ne_zero_iff (jK).injective).mpr ne
  obtain ⟨roots51,sz,roots⟩:=many
  obtain ⟨r,rp,q,qn,qd,m⟩:=w
  let u:=q*(a.map jK)^r
  have un:u≠0:=mul_ne_zero qn (pow_ne_zero r an)
  have le:roots51.card*r≤u.natDegree:=by
    calc
      _ = ∑ _x∈roots51,r:=by simp
      _ ≤ ∑ x∈roots51,u.rootMultiplicity x:=by
        apply Finset.sum_le_sum
        intro x hx
        apply (le_rootMultiplicity_iff un).mpr
        rcases mul_eq_zero.mp (z x (roots x hx)) with hj|ha
        · exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff qn).mp (m x hj (roots x hx))) _
        · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ha) _) _
      _ ≤ _:=sum_rootMultiplicity_le_natDegree (W:=u) roots51
  rw [sz] at le
  have dt:u.natDegree≤q.natDegree+r*k:=natDegree_mul_le.trans
    (Nat.add_le_add_left (by rw [natDegree_pow];exact Nat.mul_le_mul_left _ (natDegree_map_le.trans bd)) _)
  have g:=Nat.mul_le_mul_right r (show M+1+k≤S.U.natDegree by omega)
  rw [Nat.add_mul,Nat.mul_comm k] at g
  omega

private def mon51 (U v:K[X]) (n:ℕ) (i:Fin (n+1)):=U^i.val*v^(n-i.val)
private theorem zeroRows51 (many:Many51 S) (w:Witness S M) (gap:M+k<S.U.natDegree)
    (kb:k≤B) (miss:¬Witness S B) (e0:IsCoprime S.J S.e) (u0:S.U≠0)
    (uv:IsCoprime S.U (S.e^S.ℓ)) (n:ℕ)
    (f g:Fin (n+1)→K[X]) (df:∀i,(f i).natDegree≤k) (dg:∀i,(g i).natDegree≤k)
    (eq:∑i,(S.J*f i+S.e*g i)*mon51 S.U (S.e^S.ℓ) n i=0):
    ∀i,f i=0 ∧ g i=0:=by
  have step (a b:K[X]) (da:a.natDegree≤k) (db:b.natDegree≤k)
      (dv:S.U∣S.J*a+S.e*b):a=0 ∧ b=0:=by
    obtain ⟨c,hc⟩:=dv
    have gz:b=0:=by
      by_contra ne
      have gn:=(Polynomial.map_ne_zero_iff (jK).injective).mpr ne
      apply miss
      refine ⟨1,by decide,_,gn,natDegree_map_le.trans_lt (by omega),?_⟩
      intro x hj hu
      apply (rootMultiplicity_pos gn).mpr
      have en:(S.e.map jK).eval x≠0:=by
        obtain ⟨u,v,h⟩:=e0
        intro t;have hh:=congrArg (fun p:K[X]=>(p.map jK).eval x) h
        simp [hj,t] at hh
      have hh:=congrArg (fun p:K[X]=>(p.map jK).eval x) hc
      simp only [Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,hj,hu,zero_mul,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left en
    refine ⟨force51 many w gap da ?_,gz⟩
    intro x hu
    simpa [gz,hu] using congrArg (fun p:K[X]=>(p.map jK).eval x) hc
  induction n with
  | zero =>
    have hz:S.J*f 0+S.e*g 0=0:=by simpa [mon51] using eq
    intro i;fin_cases i
    exact step (f 0) (g 0) (df 0) (dg 0) (by rw [hz];exact dvd_zero _)
  | succ n ih =>
    rw [Fin.sum_univ_succ] at eq
    have fact (i:Fin (n+1)):mon51 S.U (S.e^S.ℓ) (n+1) i.succ=
        S.U*mon51 S.U (S.e^S.ℓ) n i:=by
      simp [mon51,pow_succ',mul_assoc]
    simp only [fact,mul_left_comm _ S.U,←Finset.mul_sum] at eq
    have dv:S.U∣S.J*f 0+S.e*g 0:=by
      have h:S.U∣(S.J*f 0+S.e*g 0)*(S.e^S.ℓ)^(n+1):=by
        simp only [mon51,Fin.val_zero,pow_zero,one_mul,Nat.sub_zero] at eq
        exact ⟨_,by rw [eq_neg_of_add_eq_zero_left eq];exact (mul_neg _ _).symm⟩
      exact (uv.pow_right (n:=n+1)).dvd_of_dvd_mul_right h
    have h:=step _ _ (df 0) (dg 0) dv
    rw [h.1,h.2,mul_zero,mul_zero,add_zero,zero_mul,zero_add] at eq
    have t:=ih (fun i=>f i.succ) (fun i=>g i.succ)
      (fun i=>df _) (fun i=>dg _) ((mul_eq_zero.mp eq).resolve_left u0)
    intro i
    exact Fin.cases h t i

theorem boost51 {P D:ℕ} {h l p:K[X]} (f:Frame S P D h l p)
    (many:Many51 S) (w:Witness S M) (c n k r B:ℕ)
    (cc:S.e.natDegree+max S.e.natDegree p.natDegree≤c)
    (pos:0<r) (le:r≤P) (gap:M+k<S.U.natDegree) (kb:k≤B)
    (top:D+S.e.natDegree+n*S.U.natDegree+k<(B+1)*r)
    (ct:(c+k+1)*r<2*(n+1)*(k+1)):Witness S B:=by
  by_contra miss
  let v:=S.e^S.ℓ
  let poly (x:Bool × Fin (n+1) × Fin (k+1)):=
    pick S.J S.e x.1 * mon51 S.U v n x.2.1 * Polynomial.X^x.2.2.val
  have pack:∀x,Packed S 1 (n*S.ℓ) (c+k) (poly x):=by
    obtain ⟨ja,ea,ua,va⟩:=f.pack cc
    rintro ⟨i,j,t⟩
    have a:Packed S 1 0 c (pick S.J S.e i):=by cases i;exact ea;exact ja
    have b:=((ua.pow j.val).mul (va.pow (n-j.val)))
    simp only [Nat.mul_zero,Nat.zero_add] at b
    rw [←Nat.add_mul,show j.val+(n-j.val)=n by omega] at b
    have m:Packed S 0 (n*S.ℓ) 0 (mon51 S.U v n j):=by
      exact b
    have y:=((a.mul m).shift t.val).raise (show c+0+t.val≤c+k by omega)
    simpa only [Nat.zero_add] using y
  have deg:∀x,(poly x).natDegree≤D+S.e.natDegree+n*S.U.natDegree+k:=by
    rintro ⟨i,j,t⟩
    have a:(pick S.J S.e i).natDegree≤D+S.e.natDegree:=by
      have:=f.jd;unfold pick;split <;> omega
    have b:v.natDegree≤S.U.natDegree:=by
      unfold v;rw [natDegree_pow,f.len];have:=f.top;omega
    have m:(mon51 S.U v n j).natDegree≤n*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_pow]
      apply (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left (n-j.val) b)).trans
      rw [← Nat.add_mul,show j.val+(n-j.val)=n by omega]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add a m)) (by rw [natDegree_X_pow];omega))
  have ind:∀a:Bool × Fin (n+1) × Fin (k+1)→K,a≠0 →
      (∑i,C (a i)*poly i)≠0:=by
    intro a na hz
    let b (i:Bool) (j:Fin (n+1)):=row (fun t=>a (i,j,t))
    have atI (i:Bool): (∑x:Fin (n+1) × Fin (k+1), C (a (i,x))*poly (i,x))=
        ∑j,pick S.J S.e i*b i j*mon51 S.U v n j:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      unfold b row
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      unfold poly
      ring
    rw [Fintype.sum_prod_type,Fintype.sum_bool,atI,atI,← Finset.sum_add_distrib] at hz
    simp only [pick,if_true,Bool.false_eq_true,if_false,←add_mul] at hz
    have z:=zeroRows51 many w gap kb miss f.red f.un f.redU n (b true) (b false)
      (fun _=>row_deg _) (fun _=>row_deg _) hz
    apply na
    funext ⟨i,j,t⟩
    cases i
    · exact row_zero _ (z j).2 t
    · exact row_zero _ (z j).1 t
  obtain ⟨q,qn,qd,uq⟩:=interpolateWith S poly _ _ _ r _ pack deg ind
    (by rw [f.len];exact le)
    (by simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc] using ct)
  exact miss (f.witness ⟨r,pos,q,qn,qd.trans_lt top,uq⟩)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
