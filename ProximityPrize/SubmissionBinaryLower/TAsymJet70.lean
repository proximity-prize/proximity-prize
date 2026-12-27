import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false
set_option Elab.async false
section ProofsTAsymJet70
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}

/-- The constant row only needs degree deg(e) to clear its denominator.
Use longer coefficient polynomials there than on the row containing h. -/
private def rect70 (h u v:F[X]) (k:Bool → ℕ) (i:Σ b:Bool,Bool × Fin (k b+1)):F[X] :=
 pick h 1 i.1 * pick u v i.2.1 * Polynomial.X^i.2.2.val

private theorem independent70 {u v:F[X]} (k:Bool → ℕ) (hn:h≠0) (un:u≠0)
  (uc:IsCoprime u v) (dv:v.natDegree≤u.natDegree)
  (dk:∀ i,k i<u.natDegree) (du:u.natDegree+k false<h.natDegree)
  (w:(Σ b:Bool,Bool × Fin (k b+1)) → F) (ne:w≠0) :
  (∑ i,C (w i)*rect70 h u v k i)≠0:=by
 let r (i j:Bool):=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
 let q (i:Bool):=∑ j,pick u v j*r i j
 have top:(q false).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ du
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact dv) (row_deg _))
 have eq:(∑ i,C (w i)*rect70 h u v k i)=∑ i,pick h 1 i*q i:=by
  rw[Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold rect70
  ring
 rw[eq]
 intro z
 have qz:=pair_zero hn (isCoprime_one_right) q top z
 apply ne
 funext ⟨i,j,t⟩
 exact row_zero _ (pair_zero un uc (r i) ((row_deg _).trans_lt (dk i)) (qz i) j) t

theorem Frame.asym70 (f:Frame S P D h l p) (hd:h.natDegree=D) (c k0 k1 M:ℕ)
  (cc:max S.e.natDegree p.natDegree≤c) (dk:k0<S.U.natDegree)
  (du:S.U.natDegree+k0<D) (bound:S.e.natDegree+k0≤c+k1)
  (le:k1≤k0) (low:3≤P) (high:D+S.U.natDegree+k1<(M+1)*3)
  (count:(c+k1+1)*3<2*(k0+1)+2*(k1+1)):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at hd;omega
 let k:Bool→ℕ:=fun b=>if b then k1 else k0
 let d:Bool→ℕ:=fun b=>if b then c else S.e.natDegree
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega

 let R:=rect70 h S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k1) (R z):=by
  have a:Packed S 1 0 (d z.1) (pick h 1 z.1):=by
   cases z.1
   ·exact e0
   ·exact e1
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  have bd:d z.1+k z.1≤c+k1:=by cases z.1;exact bound;exact le_rfl
  have t:=z.2.2.isLt
  simpa [R,rect70] using ((a.mul b).shift z.2.2.val).raise
   (show d z.1+0+z.2.2.val≤c+k1 by omega)
 have top (z):(R z).natDegree≤D+S.U.natDegree+k1:=by
  have b:(pick S.U (S.e^S.ℓ) z.2.1).natDegree≤S.U.natDegree:=by
   unfold pick;split;exact le_rfl;exact dv
  have a:(pick h 1 z.1).natDegree+k z.1≤D+k1:=by
   cases z.1 <;>simp [pick,k,hd] <;>omega
  apply natDegree_mul_le.trans
  have m:=natDegree_mul_le (p:=pick h 1 z.1) (q:=pick S.U (S.e^S.ℓ) z.2.1)
  rw[natDegree_X_pow]
  have t:=z.2.2.isLt
  omega
 have cnt:(c+k1+1)*3<Fintype.card (Σ b:Bool,Bool × Fin (k b+1)):=by
  simp [Fintype.card_sigma,Fintype.sum_bool,k];omega
 have sm:∀i,k i<S.U.natDegree:=by intro i;unfold k;split <;>omega
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R 1 S.ℓ (c+k1) 3 _ pk top
  (independent70 k hn f.un f.redU dv sm (by change _+k0<h.natDegree;omega)) (by rwa [f.len]) cnt
 exact ⟨3,by decide,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint8Asym70 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  2097152≤34*(U.natDegree:ℤ)+4*(B.den.natDegree:ℤ) ∧ 59920≤U.natDegree ∨ (96*Mass (A.secondG B) U sites≤2097152+35*(U.natDegree:ℤ) ∧ 96*Mass (A.secondG B) U sites≤2097152+33*(U.natDegree:ℤ)+8*(B.den.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases hi:2097152≤34*S.U.natDegree+4*B.den.natDegree
 ·left;omega
 right
 have hd:(linear emb high3).natDegree=65536:=linear_degree emb high3 16 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/32
 let k0:=2*c+S.e.natDegree
 let k1:=c+2*S.e.natDegree
 let M:=(65536+S.U.natDegree+k1)/3
 have pos:=f.un
 have nz:0<S.U.natDegree:=by omega
 have cut:=f.asym70 hd c k0 k1 M
  (by unfold c;omega) (by unfold k0 c;omega) (by unfold k0 c;norm_num at dz;omega)
  (by unfold k0 k1;omega) (by unfold k0 k1 c;omega) (by decide)
  (by unfold M;omega) (by unfold k0 k1;omega)
 have v:=bound _ (f.witness cut)
 unfold M k1 c at v
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
end ProofsTAsymJet70

section ProofsLevelU73
set_option linter.all false
set_option Elab.async false
section UnitLevels67
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

/-- Coefficients in one 32nd power block have exponents divisible by 32. -/
def Block (p:F[X]):Prop:=∃a:F[X],p=a^32
namespace Block
variable {u v:F[X]}
theorem deg (h:Block u):u.natDegree%32=0:=by
 obtain ⟨a,rfl⟩:=h
 rw[natDegree_pow]
 omega
theorem add (h:Block u) (g:Block v):Block (u+v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a+b,(add_pow_char_pow a b 2 5).symm⟩
theorem mul (h:Block u) (g:Block v):Block (u*v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a*b,(mul_pow a b 32).symm⟩
theorem sc [PerfectRing F 2] (h:Block u) (t:F):Block (C t*u):=by
 apply Block.mul _ h
 let z:=((frobeniusEquiv F 2).symm^[5]) t
 have dz:z^32=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 5
 exact ⟨C z,by rw[←map_pow,dz]⟩
end Block

structure Shape (l y:F[X]) where
 t : F[X]
 z : F[X]
 β : F
 γ : F
 δ : F
 q : F[X]
 dl : l.natDegree=16
 dy : y.natDegree=16
 dt : t.natDegree=8
 dz : z.natDegree=4
 dq : Block q
 qd : q.natDegree≤32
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
 (a≠0→a.natDegree+8≤n.natDegree) ∧ (b≠0→b.natDegree+16≤n.natDegree) ∧
 c.natDegree≤n.natDegree ∧
 (n.natDegree%32=0 ∨ n.natDegree%32=8 ∨ n.natDegree%32=16):=by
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
 have at0:a=0 ∧ (a*s.t).natDegree=0 ∨ a≠0 ∧ (a*s.t).natDegree=a.natDegree+8:=by
  by_cases z:a=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nt,dt]⟩
 have bt0:b=0 ∧ (b*l).natDegree=0 ∨ b≠0 ∧ (b*l).natDegree=b.natDegree+16:=by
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
 r.natDegree%32=0 ∨ r.natDegree%32=8 ∨ r.natDegree%32=16:=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 exact (levels67 s ha hb hc).2.2.2

variable [PerfectRing F 2]
theorem blocksSquare67 {a:F[X]} (h:Block a):Blocks67 s (a*l^2):=by
 exact ⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩

theorem slices67 (a b c:F[X]):
 let w:=a^32*l^2+b^32*l+c^32
 Blocks67 s w ∧ 32*a.natDegree≤w.natDegree ∧
 32*b.natDegree≤w.natDegree ∧ 32*c.natDegree≤w.natDegree+32 ∧
 (w=0→a=0∧b=0∧c=0):=by
 intro w
 let B:=C s.β*a^32+b^32
 let G:=a^32*s.q+c^32
 have ha:Block (a^32):=⟨a,rfl⟩
 have hb:Block B:=(ha.sc _).add ⟨b,rfl⟩
 have hg:Block G:=(ha.mul s.dq).add ⟨c,rfl⟩
 have eq:w=a^32*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,gb,_⟩:=levels67 s ha hb hg
 rw[←eq] at ab bb gb
 have da:(a^32).natDegree≤w.natDegree:=by
  by_cases z:a^32=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have db:B.natDegree≤w.natDegree:=by
  by_cases z:B=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have be:b^32=B-C s.β*a^32:=by unfold B;ring
 have ce:c^32=G-a^32*s.q:=by unfold G;ring
 refine ⟨⟨_,_,_,ha,hb,hg,eq⟩,by rwa[natDegree_pow] at da,?_,?_,?_⟩
 ·rw[←natDegree_pow,be]
  exact (natDegree_sub_le _ _).trans (max_le db ((natDegree_C_mul_le _ _).trans da))
 ·rw[←natDegree_pow,ce]
  exact (natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add da s.qd)))
 intro zw
 have za:a^32=0:=by by_contra h;have:=ab h;rw[zw,natDegree_zero] at this;omega
 have zb:B=0:=by by_contra h;have:=bb h;rw[zw,natDegree_zero] at this;omega
 rw[za,zb,zero_mul,zero_mul,zero_add,zero_add] at eq
 rw[zb,za,mul_zero,sub_zero] at be
 rw[←eq,zw,za,zero_mul,sub_zero] at ce
 exact ⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero be,eq_zero_of_pow_eq_zero ce⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A73
end UnitLevels67

section UnitRoot67
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem twice67 (p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ]

private theorem dSquare67 (p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]

private theorem d2Square67 (p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,twice67,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add]

theorem dBlock67 (a:F[X]):derivative (a^32)=0:=by
 rw[show (32:ℕ)=16*2 by decide,pow_mul,dSquare67]
private theorem d2Block67 (a:F[X]):hasseDeriv 2 (a^32)=0:=by
 rw[show (32:ℕ)=(8*2)*2 by decide,pow_mul,d2Square67,pow_mul,dSquare67]
 simp

private theorem vanish3 {x:F} {u:F[X]} (dv:(Polynomial.X-C x)^3∣u):
 u.eval x=0 ∧ (derivative u).eval x=0 ∧ (hasseDeriv 2 u).eval x=0:=by
 obtain ⟨p,rfl⟩:=dv
 rw[pow_succ,twice67,twice67,derivative_mul,derivative_mul,dSquare67]
 simp [eval_add,eval_mul]

theorem flat67 {a b c l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^3∣a^32*l^2+b^32*l+c^32):
 a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0:=by
 obtain ⟨u,v,w⟩:=vanish3 dv
 simp only[map_add,derivative_mul,dBlock67,dSquare67,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have bz:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right dl)
 simp only[map_add,twice67,dBlock67,d2Block67,d2Square67,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,bz,zero_pow (by decide:(32:ℕ)≠0)] at w
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ dl))
 simp only[eval_add,eval_mul,eval_pow,bz,az,zero_pow (by decide:(32:ℕ)≠0),
    zero_mul,zero_add] at u
 exact ⟨az,bz,eq_zero_of_pow_eq_zero u⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A73
end UnitRoot67
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A73
open B6444Field Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)

def rowY:List BF64:=[elt 3219054769039023589, elt 4905658328622405976, elt 9790303672268925674, elt 12512217216284816199, elt 15564115458513917550]
def rowH:List BF64:=[elt 1462363865569063631, elt 13441323501902239633, elt 2322049297448366215, elt 7356811269969866638, elt 495541006127658561, elt 7549703835726118081, elt 7048459002220392391, elt 17888673349677367955, elt 7210186885956321138, elt 6279147176467313812, elt 18061388202325500989, 1]
def rowT:List BF64:=[elt 13657924709529744658, elt 10691319207687222433, elt 12837109281354727646, elt 15046176037176858228]
def rowZ:List BF64:=[elt 2640793060517281414, elt 13245862441871548291, elt 15502004945857205487]
private theorem splitH:high3=plus rowY (B6444Field.shift 5 rowH):=by decide +kernel
private theorem splitL:B6444Field.sq low3=plus (plus rowT (B6444Field.scale (elt 9695297803910308202) low3)) (B6444Field.shift 5 [elt 955542819736927190]):=by decide +kernel
private theorem splitY:rowY=plus (plus (B6444Field.scale (elt 1915357188908879222) low3) (B6444Field.scale (elt 8615348176850615613) rowT)) rowZ:=by decide +kernel

theorem high67:linear η high3=linear η rowY+(linear η rowH)^32:=by
 unfold linear
 rw[splitH,lplus,lshift]
 rfl

theorem degH67:(linear η rowH).natDegree=2048:=
 linear_degree η rowH 11 (by decide) (by decide +kernel)

def shape67:Shape (linear η low3) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 9695297803910308202)
 γ:=η (elt 1915357188908879222)
 δ:=η (elt 8615348176850615613)
 q:=(linear η [elt 955542819736927190])^32
 dl:=linear_degree η low3 4 (by decide) (by decide +kernel)
 dy:=linear_degree η rowY 4 (by decide) (by decide +kernel)
 dt:=linear_degree η rowT 3 (by decide) (by decide +kernel)
 dz:=linear_degree η rowZ 2 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 32 (linear_degree_le η _ 0 (by decide))
 low:=by
  unfold linear
  rw[←lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv => lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl

theorem derivLinear67 (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,B6444Field.leval,atIndex]
 | cons a as=>
  rw[linear_cons,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]

theorem derivLow67:∃ a:F,a≠0 ∧ derivative (linear η low3)=C a:=
 ⟨_, (map_ne_zero η).mpr (show atIndex low3 0≠0 from by decide +kernel),derivLinear67 η _⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A73
end EarlierProof
end UnitThin67
end ProofsLevelU73
