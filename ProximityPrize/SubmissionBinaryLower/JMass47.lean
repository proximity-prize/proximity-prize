import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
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

section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}

private theorem mid47 (f:Frame S 256 8192 a b p)
    (lo:4096< S.U.natDegree) (hi:S.U.natDegree<4480):
    Cut S ((8192+3*S.U.natDegree)/5):=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤33:=by omega
  by_cases small:S.e.natDegree=16
  · by_cases eq:S.U.natDegree=4224
    · have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
      obtain ⟨u,v⟩:=f.axes rfl step cc
      apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
        (by rw [f.len];decide)
      · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
        dsimp only at eq
        ext <;> dsimp only <;> omega
      · omega
      · decide
    · have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
      obtain ⟨u,v⟩:=f.axes rfl step cc
      apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
        (by rw [f.len];decide)
      · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
        dsimp only at eq
        ext <;> dsimp only <;> omega
      · omega
      · decide
  · let T:=S.U.natDegree-256*S.e.natDegree
    have low:512≤ T:=by unfold T;omega
    have high:T≤4352:=by unfold T;omega
    have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
    obtain ⟨u,v⟩:=f.axes rfl step cc
    apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hj:j.val=0∨j.val=1:=by omega
      have hj':j'.val=0∨j'.val=1:=by omega
      rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
        simp only [hj,hj',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
end NewGrid

structure Caps47 (H z y m:ℤ):Prop extends Caps46 H z y m where
  level64_47:H=64→(y≤8320∧5*m≤8192+3*y)∨65536+z≤8*y
  level32_51:H=32→y≤15744→384*m≤2097152+16*z+131*y

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq47 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
  have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
  exact Nat.pow_right_injective (by decide:2 > (1:ℕ)) x

theorem caps47 (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
    (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
    (num:2^j*J.natDegree=524288+B.den.natDegree)
    (sites:Finset L):
    let U:=alphaY (C A.eta) B.num B.den
    Caps47 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
      (Mass (A.secondG B) U sites):=by
  intro U
  refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_⟩
  · intro hh
    have h6:j=6:=pow_eq47 _ 6 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
      (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    by_cases large:65536+B.den.natDegree≤8*U.natDegree
    · exact .inr (by omega)

    have old:=(caps46 A B 6 J e jn en gd ed num sites).level64_46 (by decide)
    change ((U.natDegree:ℤ)≤8320∧3*Mass (A.secondG B) U sites≤8448+(U.natDegree:ℤ))∨65536+(B.den.natDegree:ℤ)≤8*(U.natDegree:ℤ) at old
    refine .inl ⟨by omega,?_⟩
    by_cases sm:S.U.natDegree≤4096
    · have:=bound _ (f.witness (f.direct _ le_rfl))
      omega
    by_cases md:S.U.natDegree<4480
    · have:=bound _ (f.witness (mid47 f (by omega) md))
      omega
    omega
  · intro hh hy
    have h5:j=5:=pow_eq47 _ 5 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
      (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
    by_cases sm:S.U.natDegree≤8192
    · have:=bound _ (f.witness (f.direct _ le_rfl))
      omega
    have j0:S.J.natDegree=S.e.natDegree+16384:=f.jd
    let c:=S.e.natDegree+S.U.natDegree/128
    let M:=(S.J.natDegree+S.U.natDegree+3*c)/3
    have q:=f.smallSquare c (3*c) M
      (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
      (by decide) (by unfold M;omega) (by omega)
    have:=bound _ (f.witness q)
    unfold M c at this
    omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
