import ProximityPrize.SubmissionBinaryLower.JointRoutes51
import ProximityPrize.SubmissionBinaryLower.JointBot51
import ProximityPrize.SubmissionBinaryLower.JointEnd51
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
  level256G4:H=256→y=2048→m≤830
  level256G5:H=256→y=2560→m≤721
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
    obtain ⟨S,a,f,dy,dz,many,bound⟩:=prepare51 A B 7 J e jn en gd ed num sites low7 high7 4096
      (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    by_cases h:S.U.natDegree≤4096
    · have:=bound _ (route128 mixed_ne51 bot7 f many (by omega))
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
  · intro hh hy
    have h8:j=8:=pow_eq _ 8 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
      (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    have:=bound _ (f.witness (cap256b emb f (by omega)))
    omega
  · intro hh hy
    have h8:j=8:=pow_eq _ 8 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
      (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have shape:=f.top
    obtain ⟨_,cut⟩:=cap256c emb f (by omega)
    have:=bound _ (f.witness cut)
    omega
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


structure Caps46 (H z y m:ℤ):Prop extends Caps H z y m where
  level64_46:H=64→(y≤8320∧3*m≤8448+y)∨65536+z≤8*y
  level128_46:H=128→(y≤4352∧100*m≤43000+59*y)∨4608≤ y

  level32_50:H=32→(y≤15744∧3*m≤17408+y)∨15808≤ y
  level64_50:H=64→(y≤8576∧3*m≤8448+y)∨548864+16*z≤67*y
  mass_le:m≤y
  level32E:H=32→y≤18752→5*m≤21504+2*y
  level32G:H=32→y≤18752→3*m≤17408+y
  level64G:H=64→y≤9344→2*m≤y+400
  level128G:H=128→y≤6400→2*m≤y+200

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
  let H:ℤ:=((2^j:ℕ):ℤ)
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let m:=Mass (A.secondG B) U sites
  have h5:H=32→(y≤18752→5*m≤21504+2*y) ∧ ((y≤15744∧3*m≤17408+y)∨15808≤ y):=by
    intro hh
    have h:j=5:=pow_eq46 _ 5 hh
    subst j
    have b:y≤18752→5*m≤21504+2*y:=fun hy=>level32E51 mixed_ne51 A B J e jn en gd ed num sites
      (show U.natDegree≤18752 by omega)
    refine ⟨b,?_⟩
    obtain ⟨S,a,f,dy,_⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
      (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
    change S.U.natDegree=U.natDegree at dy
    have t:=f.top
    by_cases sm:y≤15744
    · have:=b (by omega)
      exact .inl (by omega)
    exact .inr (by omega)
  have h6:H=64→(y≤9344→2*m≤y+400) ∧ ((y≤8320∧3*m≤8448+y)∨65536+z≤8*y) ∧
      ((y≤8576∧3*m≤8448+y)∨548864+16*z≤67*y):=by
    intro hh
    have h:j=6:=pow_eq46 _ 6 hh
    subst j
    obtain ⟨S,a,f,dy,dz,many,bound⟩:=prepare51 A B 6 J e jn en gd ed num sites low6 high6 8192
      (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=64*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→m≤(M:ℤ) at bound
    have b:y≤9344→2*m≤y+400:=by
      intro sm
      have:=bound _ (route64 mixed_ne51 bot6 f many (by omega))
      omega
    have t:=f.top
    refine ⟨b,?_,?_⟩ <;> by_cases sm:y≤9344
    all_goals first | (have:=b sm;omega) | omega
  have h7:H=128→(y≤6400→2*m≤y+200) ∧ ((y≤4352∧100*m≤43000+59*y)∨4608≤y):=by
    intro hh
    have h:j=7:=pow_eq46 _ 7 hh
    subst j
    obtain ⟨S,a,f,dy,dz,many,bound⟩:=prepare51 A B 7 J e jn en gd ed num sites low7 high7 4096
      (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
    change S.U.natDegree=U.natDegree at dy
    change ∀ M:ℕ,Witness S M→m≤(M:ℤ) at bound
    have b:y≤6400→2*m≤y+200:=by
      intro sm
      have:=bound _ (route128 mixed_ne51 bot7 f many (by omega))
      omega
    refine ⟨b,?_⟩
    have t:=f.top
    by_cases sm:y≤4352
    · have:=b (by omega)
      exact .inl (by omega)
    exact .inr (by omega)
  refine ⟨caps A B j J e jn en gd ed num sites,fun h=>(h6 h).2.1,fun h=>(h7 h).2,
    fun h=>(h5 h).2,fun h=>(h6 h).2.2,mass_le51 _ _ _,fun h=>(h5 h).1,?_,
    fun h=>(h6 h).1,fun h=>(h7 h).1⟩
  intro hh hy
  have:=(h5 hh).1 hy
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
