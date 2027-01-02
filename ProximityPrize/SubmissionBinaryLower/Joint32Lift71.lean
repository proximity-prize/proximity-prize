import ProximityPrize.SubmissionBinaryLower.LevelBalance71
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.DE.u57
open Polynomial Fq
open scoped Classical BigOperators
noncomputable section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
variable {S:Source K}{p:K[X]}
private def mbx:uk4.aSI 6 1 Kl:=
 ⟨[iU 17935413881576224609],[iU 7637366165016058373],
  by decide,by decide,by decide+kernel,by decide+kernel⟩
local notation "emb" => (algebraMap BF64 K)
local notation "Hi" => linear emb Kl
local notation "Lo" => linear emb Cz
private lemma mmt(u:ℕ)(l:1472<=u)(n:u<=2432)
 (m:128∣u)(o:u≠2048):
 Function.Injective (fun z:Fin (1+1)×Fin (73+1)×Fin (0+1)×Fin (127+1)=>
   z.1.val*16384+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have a (i j i' j' x x':ℕ)(li:i<=1)(lxx:x<=127)(lx:x'<=127)
     (h:i*16384+j*u+x=i'*16384+j'*u+x')(li':i'<=1):j<=j':=by
   by_contra! e
   obtain⟨v,hv⟩ := Nat.exists_eq_add_of_le e.le
   rw[hv,add_mul] at h
   have p:v<=11:=by
     by_contra! b
     have c:12*1472<=v*u:=Nat.mul_le_mul b l
     omega
   have f:1<=v:=by omega
   interval_cases v<;>omega
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only[Nat.mul_zero,add_zero] at eq
 have g:=a _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have d:=a _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw[le_antisymm g d] at eq
 ext<;>dsimp only<;>omega
lemma bNb(f:Frame S 128 16384 Hi Lo p)(a:S.U.Separable)
  (n:1472<=S.U.natDegree)(m:S.U.natDegree<=7040)
  (l:S.U.natDegree=2048->S.e.natDegree≠0):
  ∃ M:ℕ,Witness S M/\128*M<=17408+68*S.U.natDegree:=by
 have g:(Hi).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases h:S.U.natDegree<=2432
 ·have d:∃ M:ℕ,Witness S M/\M+304<S.U.natDegree:=by
   by_cases k:0<S.e.natDegree
   ·let M:=(16447+83*S.U.natDegree)/128
    have c:Pb S M:=Frame.uv6 emb mbx f g k 1 63 19 83 128 _
     (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
    exact⟨M,f.witness c,by unfold M;omega⟩
   have j:S.e.natDegree=0:=by omega
   have o:S.U.natDegree≠2048:=fun e=>l e j
   have b:0+max 0 p.natDegree<=19:=by omega
   obtain⟨u,v⟩:=f.ae1 j (T:=S.U.natDegree) (by omega) b
   let M:=(16511+73*S.U.natDegree)/128
   have c:Pb S M:=by
    apply FU u v (flat S) 1 73 0 127 128 _ (by decide) (by rw[f.len]<;>decide)
    ·exact mmt _ n h (by omega) o
    ·unfold M;omega
    ·decide
   exact⟨M,f.witness c,by unfold M;omega⟩
  obtain⟨M,w,room⟩:=d
  let T:=(16688+68*S.U.natDegree)/128
  have v:=f.ujm a g w 19 304 68 128 T (by omega) room (by unfold T;omega)
    (by decide) (by decide) (by unfold T;omega) (by decide)
  exact⟨T,v,by unfold T;omega⟩
 obtain⟨M,w,room⟩:=f.hBm a (by omega) m
 let T:=(16824+72*S.U.natDegree)/128
 have v:=f.ujm a g w 55 440 72 128 T (by omega) (by omega) (by unfold T;omega)
   (by decide) (by decide) (by unfold T;omega) (by decide)
 let B:=(17264+68*S.U.natDegree)/128
 have t:=f.ujm a g v 55 880 68 128 B (by omega) (by unfold T;omega) (by unfold B;omega)
   (by decide) (by decide) (by unfold B;omega) (by decide)
 exact⟨B,t,by unfold B;omega⟩
