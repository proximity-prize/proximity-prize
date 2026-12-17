import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalFieldSplit1044
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
set_option autoImplicit false
section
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

structure Caps (H z y m:ℤ):Prop where
  level32:H=32→y≤15104→3*m≤17408+y
  level64:H=64→y≤7808→3*m≤8448+y
  level128:H=128→(y≤4096∧100*m≤43000+59*y)∨4352≤ y
  level256:H=256 →
    (y=512∧z=0∧m≤1)∨(y=1024∧z=0∧m≤128) ∨
    (y=1536∧z=256∧m≤480)∨(y=2048∧m≤880) ∨
    (y=2560∧z=512∧m≤1600)∨3072≤ y
  level512:H=512 →
    (y=1024∧z=0∧m≤1)∨(y=2048∧z=0∧m≤256)∨3072≤ y
  level1024:H=1024→(y=2048∧z=0∧m≤1)∨4096≤ y
  pow:1024< H→2048≤ H

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
  have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
  exact Nat.pow_right_injective (by decide:2 > (1:ℕ)) x

theorem caps (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
    (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
    (num:2^j*J.natDegree=524288+B.den.natDegree)
    (sites:Finset L):
    let U:=alphaY (C A.eta) B.num B.den
    Caps ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
      (Mass (A.secondG B) U sites):=by
  intro U
  constructor
  · intro hh
    have h5:j=5:=pow_eq _ 5 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
      (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    intro h
    have:=bound _ (f.witness (f.cap32 (by omega)))
    omega
  · intro hh
    have h6:j=6:=pow_eq _ 6 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
      (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    intro h
    have:=bound _ (f.witness (f.cap64 (by omega)))
    omega
  · intro hh
    have h7:j=7:=pow_eq _ 7 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
      (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    by_cases h:S.U.natDegree≤4096
    · have:=bound _ (f.witness (cap128 emb f h))
      exact Or.inl (by omega)
    exact Or.inr (by omega)
  · intro hh
    have h8:j=8:=pow_eq _ 8 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
      (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    by_cases h:S.U.natDegree=512
    · have:=bound _ (f.single (by omega) (by omega) (inject8 _))
      exact Or.inl (by omega)
    right
    by_cases h1:S.U.natDegree=1024
    · have:=bound _ (f.witness (rank81 emb f (by omega) (by omega)))
      exact Or.inl (by omega)
    right
    by_cases h2:S.U.natDegree=1536
    · obtain ⟨de,cut⟩:=cap256a emb f h2
      have:=bound _ (f.witness cut)
      exact Or.inl (by omega)
    right
    by_cases h3:S.U.natDegree=2048
    · have:=bound _ (f.witness (cap256b emb f h3))
      exact Or.inl (by omega)
    right
    by_cases h4:S.U.natDegree=2560
    · obtain ⟨de,cut⟩:=cap256c emb f h4
      have:=bound _ (f.witness cut)
      exact Or.inl (by omega)
    exact Or.inr (by omega)
  · intro hh
    have h9:j=9:=pow_eq _ 9 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
      (by decide) (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    by_cases h:S.U.natDegree=1024
    · have:=bound _ (f.single (by omega) (by omega) (inject9 _))
      exact Or.inl (by omega)
    right
    by_cases h1:S.U.natDegree=2048
    · have:=bound _ (f.witness (rank91 emb f (by omega) (by omega)))
      exact Or.inl (by omega)
    exact Or.inr (by omega)
  · intro hh
    have h10:j=10:=pow_eq _ 10 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 10 J e jn en gd ed num sites low10 high10 512
      (by decide) (linear_degree emb low10 11 (by decide) (by decide +kernel)) split10
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    by_cases h:S.U.natDegree=2048
    · have:=bound _ (f.single (by omega) (by omega) (inject10 _))
      exact Or.inl (by omega)
    exact Or.inr (by omega)
  · intro hi
    have jj:11≤ j:=by
      by_contra! h
      have up:(2:ℕ)^j≤1024:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j≤10 by omega)
      omega
    exact_mod_cast (show 2048≤(2:ℕ)^j from Nat.pow_le_pow_right (by decide:0<(2:ℕ)) jj)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
section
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

/-- The two axes have steps 8192 and 128. A rectangular grid can use
    a much shorter third coordinate than the four-term square. -/
private theorem short46 (f:Frame S 256 8192 a b p)
    (dd:S.e.natDegree≤32) (dt:S.U.natDegree=256*S.e.natDegree+128):
    Cut S ((8448+S.U.natDegree)/3):=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤64:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 3 31 0 127 51 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem long46 (f:Frame S 256 8192 a b p)
    (lt:7808< S.U.natDegree)
    (upper:8*S.U.natDegree < 65536+64*S.e.natDegree)
    (dt:S.U.natDegree=256*p.natDegree):
    Cut S ((8448+S.U.natDegree)/3):=by
  have t:=f.top
  let T:=S.U.natDegree-256*S.e.natDegree
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤63:=by omega
  have low:256≤ T:=by unfold T;omega
  have high:T≤7936:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 1 1 0 192 3 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hj:j.val=0∨j.val=1:=by omega
    have hj':j'.val=0∨j'.val=1:=by omega
    rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
      simp only [hj,hj',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem cap64_46 (f:Frame S 256 8192 a b p)
    (upper:8*S.U.natDegree < 65536+64*S.e.natDegree):
    S.U.natDegree≤8320∧Cut S ((8448+S.U.natDegree)/3):=by
  have t:=f.top
  refine ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree≤7808
  · exact f.cap64 sm
  by_cases dt:S.U.natDegree=256*S.e.natDegree+128
  · exact short46 f (by omega) dt
  exact long46 f (by omega) upper (by omega)

private theorem cap128_46 (f:Frame S 512 4096 a b p)
    (dt:S.U.natDegree=4352):Cut S (430+59*S.U.natDegree/100):=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤16:=by omega
  have step:S.U.natDegree=512*S.e.natDegree+256:=by omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 1 3 0 127 7 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · omega
  · decide
private theorem cap32_50 (f:Frame S 128 16384 a b p) (y:S.U.natDegree≤15744):
    Cut S ((17408+S.U.natDegree)/3):=by
  by_cases sm:S.U.natDegree≤15104
  · exact f.cap32 sm
  have t:=f.top
  have j:=f.jd
  exact f.smallSquare (S.e.natDegree+123) (3*(S.e.natDegree+123)) _
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)

private theorem short50 (f:Frame S 256 8192 a b p)
    (dd:S.e.natDegree≤33) (dt:S.U.natDegree=256*S.e.natDegree+128):
    Cut S ((8448+S.U.natDegree)/3):=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤66:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 7 63 0 127 111 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem long50 (f:Frame S 256 8192 a b p)
    (dt:S.U.natDegree=8448) (lo:2≤S.e.natDegree):
    Cut S ((8448+S.U.natDegree)/3):=by
  have t:=f.top
  let T:=S.U.natDegree-256*S.e.natDegree
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤65:=by omega
  have low:256≤ T:=by unfold T;omega
  have high:T≤7936:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 1 1 0 198 3 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hj:j.val=0∨j.val=1:=by omega
    have hj':j'.val=0∨j'.val=1:=by omega
    rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
      simp only [hj,hj',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem cap64_50 (f:Frame S 256 8192 a b p)
    (small:67*S.U.natDegree < 548864+16*(64*S.e.natDegree)):
    S.U.natDegree≤8576∧Cut S ((8448+S.U.natDegree)/3):=by
  have t:=f.top
  refine ⟨by omega,?_⟩
  by_cases upper:8*S.U.natDegree < 65536+64*S.e.natDegree
  · exact (cap64_46 f upper).2
  by_cases dt:S.U.natDegree=256*S.e.natDegree+128
  · exact short50 f (by omega) dt
  exact long50 f (by omega) (by omega)

end NewGrid

structure Caps46 (H z y m:ℤ):Prop extends Caps H z y m where
  level64_46:H=64→(y≤8320∧3*m≤8448+y)∨65536+z≤8*y
  level128_46:H=128→(y≤4352∧100*m≤43000+59*y)∨4608≤ y

  level32_50:H=32→(y≤15744∧3*m≤17408+y)∨15808≤ y
  level64_50:H=64→(y≤8576∧3*m≤8448+y)∨548864+16*z≤67*y

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq46 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
  have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
  exact Nat.pow_right_injective (by decide:2 > (1:ℕ)) x

theorem caps46 (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
    (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
    (num:2^j*J.natDegree=524288+B.den.natDegree)
    (sites:Finset L):
    let U:=alphaY (C A.eta) B.num B.den
    Caps46 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
      (Mass (A.secondG B) U sites):=by
  intro U
  refine ⟨caps A B j J e jn en gd ed num sites,?_,?_,?_,?_⟩
  · intro hh
    have h6:j=6:=pow_eq46 _ 6 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
      (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    by_cases large:65536+B.den.natDegree≤8*U.natDegree
    · exact .inr (by omega)
    obtain ⟨upper,cut⟩:=cap64_46 f (by omega)
    have:=bound _ (f.witness cut)
    exact .inl (by omega)
  · intro hh
    have h7:j=7:=pow_eq46 _ 7 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
      (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
    by_cases h:S.U.natDegree≤4096
    · have:=bound _ (f.witness (cap128 emb f h))
      exact .inl (by omega)
    by_cases h1:S.U.natDegree=4352
    · have:=bound _ (f.witness (cap128_46 f h1))
      exact .inl (by omega)
    exact .inr (by omega)

  · intro hh
    have h5:j=5:=pow_eq46 _ 5 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
      (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
    by_cases sm:S.U.natDegree≤15744
    · have:=bound _ (f.witness (cap32_50 f sm))
      exact .inl (by omega)
    exact .inr (by omega)
  · intro hh
    have h6:j=6:=pow_eq46 _ 6 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
      (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=64*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    by_cases large:548864+16*B.den.natDegree≤67*U.natDegree
    · exact .inr (by omega)
    obtain ⟨upper,cut⟩:=cap64_50 f (by omega)
    have:=bound _ (f.witness cut)
    exact .inl (by omega)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
