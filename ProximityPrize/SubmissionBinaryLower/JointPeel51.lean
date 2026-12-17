import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Peel51
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
variable {F:Type} [Field F] {S:Source F} {P D n m:ℕ} {f g r s h l p:F[X]}
noncomputable section

def Head (f:F[X]) (n:ℕ) (r:F[X]):Prop:=∃a:F,f=C a*Polynomial.X^n+r

theorem Head.add (u:Head f n r) (v:Head g n s):Head (f+g) n (r+s):=by
  obtain ⟨a,rfl⟩:=u
  obtain ⟨b,rfl⟩:=v
  exact ⟨a+b,by rw [map_add,add_mul,add_add_add_comm]⟩

theorem Head.scale (u:Head f n r) (b:F):Head (C b*f) n (C b*r):=by
  obtain ⟨a,rfl⟩:=u
  exact ⟨b*a,by rw [mul_add,map_mul,mul_assoc]⟩

theorem Head.id (f:F[X]) (n:ℕ):Head f n f:=⟨0,by simp⟩

theorem Head.coeff (u:Head f n r) (i:ℕ) (ne:i≠n):r.coeff i=f.coeff i:=by
  obtain ⟨a,rfl⟩:=u
  simp [coeff_add,coeff_C_mul,coeff_X_pow,ne,Ne.symm ne]

theorem peel (df:f.natDegree≤n) (pos:0<n):∃r,Head f n r∧r.natDegree<n:=by
  let a:=f.coeff n
  let r:=f-C a*Polynomial.X^n
  refine ⟨r,⟨a,by unfold r; abel⟩,?_⟩
  have le:r.natDegree≤n:=(natDegree_sub_le _ _).trans (max_le df
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le))
  by_contra! hf
  have rn:r≠0:=by intro z;rw [z,natDegree_zero] at hf;omega
  have q:r.coeff r.natDegree≠0:=leadingCoeff_ne_zero.mpr rn
  rw [le.antisymm hf] at q
  exact q (by simp [r,coeff_sub,coeff_C_mul,a])

theorem Head.nonzero {a:F} (e:f=C a*Polynomial.X^n+r) (df:f.natDegree=n)
    (dr:r.natDegree<n):a≠0:=by
  intro z
  rw [z,map_zero,zero_mul,zero_add] at e
  rw [e] at df
  omega

theorem cancel (u:Head f n r) (v:Head g n s) (dr:r.natDegree<n) (ds:s.natDegree<n)
    (dg:g.natDegree=n) (pf:Packed S 0 0 8 f) (pg:Packed S 0 0 0 g):
    ∃c:F,(f.natDegree=n→c≠0)∧Packed S 0 0 8 (r+C c*s):=by
  obtain ⟨a,ha⟩:=u
  obtain ⟨b,hb⟩:=v
  have bn:=Head.nonzero hb dg ds
  refine ⟨-a/b,fun df=>div_ne_zero (neg_ne_zero.mpr (Head.nonzero ha df dr)) bn,?_⟩
  have e:f+C (-a/b)*g=r+C (-a/b)*s:=by
    rw [ha,hb,mul_add,←mul_assoc,←map_mul,div_mul_cancel₀ _ bn,map_neg]
    ring
  rw [←e]
  exact pf.add ((pg.scale _).raise (by decide))

theorem larger {a:F} (ne:a≠0) (lt:r.natDegree<s.natDegree):
    (r+C a*s).natDegree=s.natDegree:=by
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C_mul ne];exact lt),natDegree_C_mul ne]

theorem Head.cube [CharP F 2] (u:Head f n r) (df:f.natDegree=n) (dr:r.natDegree<n) (rp:0<r.natDegree):
    ∃s,Head (f^3) (3*n) s∧s.natDegree=2*n+r.natDegree:=by
  obtain ⟨a,ha⟩:=u
  have an:=Head.nonzero ha df dr
  let b:F[X]:=C a*Polynomial.X^n
  have db:b.natDegree=n:=by rw [show b=C a*Polynomial.X^n from rfl,natDegree_C_mul an,natDegree_X_pow]
  have bn:b≠0:=by intro z;rw [z,natDegree_zero] at db;omega
  have nz:r≠0:=by intro z;rw [z,natDegree_zero] at rp;omega
  have sq:(b+r)^2=b^2+r^2:=add_pow_char_pow b r 2 1
  refine ⟨b^2*r+r^2*f,⟨a^3,?_⟩,?_⟩
  · have t:C (a^3)*Polynomial.X^(3*n)=b^3:=by rw [map_pow,Nat.mul_comm,pow_mul,←mul_pow]
    rw [t,pow_succ f 2,show f^2=b^2+r^2 from by rw [ha];exact sq,add_mul]
    change f=b+r at ha
    rw [ha]
    ring
  · have d:(b^2*r).natDegree=2*n+r.natDegree:=by
      rw [natDegree_mul (pow_ne_zero _ bn) nz,natDegree_pow,db]
    have e:(r^2*f).natDegree≤2*r.natDegree+n:=natDegree_mul_le.trans (by rw [natDegree_pow,df])
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),d]

theorem Head.twist [CharP F 2] (u:Head f n r) (j:ℕ):
    Head (f^(2^j)) (2^j*n) (r^(2^j)):=by
  obtain ⟨a,rfl⟩:=u
  exact ⟨a^(2^j),by rw [add_pow_char_pow _ _ 2,mul_pow,map_pow,Nat.mul_comm (2^j) n,pow_mul]⟩

theorem loose {a b c:ℕ} (en:S.e≠0) (ed:S.e.natDegree=0)
    (pk:Packed S a b c f):Packed S 0 0 c f:=by
  obtain ⟨z,hz⟩:=natDegree_eq_zero.mp ed
  have zn:z≠0:=by intro e;apply en;rw [←hz,e,map_zero]
  obtain ⟨W,dw,w⟩:=pk
  refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
  intro R _ _ σ x y nil hJ hU he
  have h:=w R σ x y nil hJ hU he
  rw [←hz,eval₂_C] at h
  rw [pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,←h,
    ←mul_assoc,←map_pow,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]

theorem setup [CharP F 2] (t:Frame S P D h l p) (ed:S.e.natDegree=0)
    (dp:p.natDegree≤8):
    Packed S 0 0 8 S.J ∧ Packed S 0 0 0 S.U:=by
  obtain ⟨a,_,b,_⟩:=t.pack (c:=8) (by omega)
  exact ⟨loose t.en ed a,loose t.en ed b⟩

theorem upper [CharP F 2] (t:Frame S P D h l p) (ed:S.e.natDegree=0)
    (sp:Sparse h) (dp:p.natDegree≤8) (big:8<n) (hi:n=2^m)
    (d:D=4*n):
    ∃r s,Head S.J D r ∧ r.natDegree≤2*n ∧ Head r (2*n) s ∧ s.natDegree≤n:=by
  have sparse (i:ℕ) (lt:n< i) (nz:S.J.coeff i≠0):∃j,i=2^j:=by
    obtain ⟨z,hz⟩:=natDegree_eq_zero.mp ed
    rw [t.ej,←hz,mul_comm h,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (show p.natDegree< i by omega),add_zero] at nz
    exact sp i (by omega) (right_ne_zero_of_mul nz)
  have bit (i:ℕ) (lt:n< i) (up:i<D) (nz:S.J.coeff i≠0):i=2*n:=by
    obtain ⟨j,rfl⟩:=sparse i lt nz
    have lo:m<j:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp (by omega)
    have top:j<m+2:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp
      (by rw [pow_add];omega)
    rw [show j=m+1 by omega,pow_succ];omega
  obtain ⟨r,a,b⟩:=peel (f:=S.J) (n:=D) (by rw [t.jd,ed,zero_add]) (by omega)
  have dr:r.natDegree≤2*n:=by
    by_contra! x
    have nz:r.coeff r.natDegree≠0:=leadingCoeff_ne_zero.mpr (by intro z;rw [z,natDegree_zero] at x;omega)
    rw [a.coeff _ b.ne] at nz
    have:=bit _ (by omega) b nz
    omega
  obtain ⟨s,c,e⟩:=peel dr (by omega)
  refine ⟨r,s,a,dr,c,?_⟩
  by_contra! x
  have nz:s.coeff s.natDegree≠0:=leadingCoeff_ne_zero.mpr (by intro z;rw [z,natDegree_zero] at x;omega)
  rw [c.coeff _ e.ne,a.coeff _ (by omega)] at nz
  have:=bit _ x (by omega) nz
  omega

theorem lower [CharP F 2] {j:ℕ} (t:Frame S (2^j) D h l p) (ed:S.e.natDegree=0)
    (dl:l.natDegree≤2^j/2) (u:Head p n r) (rp:0<r.natDegree):
    ∃v,Head S.U (2^j*n) v ∧ v.natDegree=2^j*r.natDegree ∧
      ∀b w,Head r b w → ∃z,Head v (2^j*b) z ∧ z.natDegree≤max (2^j/2) (2^j*w.natDegree) ∧
        (0<w.natDegree → z.natDegree=2^j*w.natDegree):=by
  let L:=l*S.e^S.ℓ
  have dL:L.natDegree≤2^j/2:=natDegree_mul_le.trans (by rw [natDegree_pow,ed,mul_zero,add_zero];exact dl)
  have pos:0<(2:ℕ)^j:=by positivity
  have lo:=Nat.le_mul_of_pos_right (2^j) rp
  refine ⟨L+r^(2^j),?_,?_,?_⟩
  · rw [t.eu,t.len]
    unfold L
    rw [t.len]
    exact (Head.id _ _).add (u.twist j)
  · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow];omega),natDegree_pow]
  intro b w a
  refine ⟨L+w^(2^j),(Head.id _ _).add (a.twist j),(natDegree_add_le _ _).trans
    (max_le_max dL (natDegree_pow _ _).le),?_⟩
  intro wp
  have hw:=Nat.le_mul_of_pos_right (2^j) wp
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow];omega),natDegree_pow]

theorem pay [CharP F 2] (t:Frame S P D h l p)
    (low:41≤P) (pk:Packed S 0 0 8 f) (u:Packed S 0 0 0 S.U)
    (band:(S.U.natDegree=1024 ∧ f.natDegree=5632) ∨
      (S.U.natDegree=2048 ∧ (f.natDegree=3072 ∨ f.natDegree=5120 ∨ f.natDegree=5632 ∨ f.natDegree=7168)))
    (fee:f.natDegree+20*S.U.natDegree+328<(m+1)*41):Cut S m:=by
  have ax:Axis S 0 0 8 0 f.natDegree:=
    ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (show 0≤8 by decide)⟩,
      ⟨f,by intro eq;rw [eq,natDegree_zero] at band;omega,by omega,pk⟩⟩
  have ay:Axis S 0 0 0 0 S.U.natDegree:=
    ⟨⟨1,one_ne_zero,natDegree_one,by simpa using Packed.const S 1⟩,⟨S.U,t.un,by omega,u⟩⟩
  apply grid ax ay (flat S) 1 20 0 328 41 _ (by decide) (by rwa [t.len])
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    rcases band with ⟨a,b⟩|⟨a,b|b|b|b⟩ <;> rw [a,b] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Peel51
