import ProximityPrize.SubmissionBinaryLower.JointEight63
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

/-- Coefficients in one 64th power block have exponents divisible by 64. -/
def Block (p:F[X]):Prop:=∃a:F[X],p=a^64
namespace Block
variable {u v:F[X]}
theorem deg (h:Block u):u.natDegree%64=0:=by
 obtain ⟨a,rfl⟩:=h
 rw[natDegree_pow]
 omega
theorem add (h:Block u) (g:Block v):Block (u+v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a+b,(add_pow_char_pow a b 2 6).symm⟩
theorem mul (h:Block u) (g:Block v):Block (u*v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a*b,(mul_pow a b 64).symm⟩
theorem sc [PerfectRing F 2] (h:Block u) (t:F):Block (C t*u):=by
 apply Block.mul _ h
 let z:=((frobeniusEquiv F 2).symm^[6]) t
 have dz:z^64=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 6
 exact ⟨C z,by rw[←map_pow,dz]⟩
end Block

structure Shape (l y:F[X]) where
 t : F[X]
 z : F[X]
 β : F
 γ : F
 δ : F
 q : F[X]
 dl : l.natDegree=32
 dy : y.natDegree=32
 dt : t.natDegree=16
 dz : z.natDegree=8
 dq : Block q
 qd : q.natDegree≤64
 low : l^2=t+C β*l+q
 high : y=C γ*l+C δ*t+z

theorem dom67 {p q:F[X]} (ne:p.natDegree≠q.natDegree) :
 (p+q).natDegree=max p.natDegree q.natDegree:=by
 rcases lt_or_gt_of_ne ne with lt|gt
 ·rw[natDegree_add_eq_right_of_natDegree_lt lt,max_eq_right lt.le]
 rw[natDegree_add_eq_left_of_natDegree_lt gt,max_eq_left gt.le]

variable {l y:F[X]} (s:Shape l y)
theorem levels67 {a b c:F[X]} (ha:Block a) (hb:Block b) (hc:Block c) :
 let n:=a*s.t+b*l+c
 (a≠0→a.natDegree+16≤n.natDegree) ∧ (b≠0→b.natDegree+32≤n.natDegree) ∧
 c.natDegree≤n.natDegree ∧
 (n.natDegree%64=0 ∨ n.natDegree%64=16 ∨ n.natDegree%64=32):=by
 have dt:=s.dt
 have dl:=s.dl
 have da:=ha.deg
 have db:=hb.deg
 have dc:=hc.deg
 have nt:s.t≠0:=by intro eq;rw[eq,natDegree_zero] at dt;omega
 have nl:l≠0:=by intro eq;rw[eq,natDegree_zero] at dl;omega
 have step:(a*s.t+b*l).natDegree=max (a*s.t).natDegree (b*l).natDegree:=by
  by_cases za:a=0
  ·simp[za]
  by_cases zb:b=0
  ·simp[zb]
  apply dom67
  rw[natDegree_mul za nt,natDegree_mul zb nl]
  omega
 have at0:a=0 ∧ (a*s.t).natDegree=0 ∨ a≠0 ∧ (a*s.t).natDegree=a.natDegree+16:=by
  by_cases z:a=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nt,dt]⟩
 have bt0:b=0 ∧ (b*l).natDegree=0 ∨ b≠0 ∧ (b*l).natDegree=b.natDegree+32:=by
  by_cases z:b=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nl,dl]⟩
 dsimp only
 by_cases zero:a=0∧b=0
 ·simp [zero.1,zero.2,dc]
 have step2:(a*s.t+b*l+c).natDegree=max (a*s.t+b*l).natDegree c.natDegree:=by
  apply dom67
  rcases at0 with a0|a0 <;> rcases bt0 with b0|b0
  ·exact (zero ⟨a0.1,b0.1⟩).elim
  all_goals omega
 rw[step2,step]
 rcases at0 with a0|a0 <;> rcases bt0 with b0|b0
 all_goals
  refine ⟨?_,?_,by omega,?_⟩
  ·intro h;first| exact (h a0.1).elim | omega
  ·intro h;first| exact (h b0.1).elim | omega
  ·omega

def Blocks67 (s:Shape l y) (r:F[X]):Prop:=
 ∃a b c:F[X],Block a ∧ Block b ∧ Block c ∧ r=a*s.t+b*l+c

theorem Blocks67.plus {s:Shape l y} {r v:F[X]}
 (h:Blocks67 s r) (g:Blocks67 s v):Blocks67 s (r+v):=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 obtain ⟨d,e,f,hd,he,hf,rfl⟩:=g
 exact ⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩

theorem Blocks67.rest {s:Shape l y} {r:F[X]} (h:Blocks67 s r):
 r.natDegree%64=0 ∨ r.natDegree%64=16 ∨ r.natDegree%64=32:=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 exact (levels67 s ha hb hc).2.2.2

variable [PerfectRing F 2]
theorem blocksSquare67 {a:F[X]} (h:Block a):Blocks67 s (a*l^2):=by
 exact ⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩

theorem slices67 (a b c:F[X]):
 let w:=a^64*l^2+b^64*l+c^64
 Blocks67 s w ∧ 64*a.natDegree≤w.natDegree ∧
 64*b.natDegree≤w.natDegree ∧ 64*c.natDegree≤w.natDegree+64 ∧
 (w=0→a=0∧b=0∧c=0):=by
 intro w
 let B:=C s.β*a^64+b^64
 let G:=a^64*s.q+c^64
 have ha:Block (a^64):=⟨a,rfl⟩
 have hb:Block B:=(ha.sc _).add ⟨b,rfl⟩
 have hg:Block G:=(ha.mul s.dq).add ⟨c,rfl⟩
 have eq:w=a^64*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,gb,_⟩:=levels67 s ha hb hg
 rw[←eq] at ab bb gb
 have da:(a^64).natDegree≤w.natDegree:=by
  by_cases z:a^64=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have db:B.natDegree≤w.natDegree:=by
  by_cases z:B=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have be:b^64=B-C s.β*a^64:=by unfold B;ring
 have ce:c^64=G-a^64*s.q:=by unfold G;ring
 refine ⟨⟨_,_,_,ha,hb,hg,eq⟩,by rwa[natDegree_pow] at da,?_,?_,?_⟩
 ·rw[←natDegree_pow,be]
  exact (natDegree_sub_le _ _).trans (max_le db ((natDegree_C_mul_le _ _).trans da))
 ·rw[←natDegree_pow,ce]
  exact (natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add da s.qd)))
 intro zw
 have za:a^64=0:=by by_contra h;have:=ab h;rw[zw,natDegree_zero] at this;omega
 have zb:B=0:=by by_contra h;have:=bb h;rw[zw,natDegree_zero] at this;omega
 rw[za,zb,zero_mul,zero_mul,zero_add,zero_add] at eq
 rw[zb,za,mul_zero,sub_zero] at be
 rw[←eq,zw,za,zero_mul,sub_zero] at ce
 exact ⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero be,eq_zero_of_pow_eq_zero ce⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
