import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.TFrame70
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem SRR {kind:ZR} {s:lI} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (fj:9<=j) (ft:Frame j 6 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (node:s.Np=0 ->(kind.lowAllowance=1 \/kind.threeCredit=1) ->s.RE=0)
  (WW:s.Np=0 ->2*s.Xq+s.RE=1 ->
    s.Np-s.W4=1 ->s.tE<=1)
  (Wu:0<s.Np ->s.ABa<s.Np ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE) ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=64*n):
  169*db+106*dp<=53*s.tE+53*(2*s.Xq+s.RE)-106*s.RE-
    10*(s.Np-s.W4)-53*s.Np+63*kind.lowAllowance-
    212*kind.threeCredit+53*(64*D)+142*(if 0<s.Np then s.RE else 0):=by
 have gd:(2:ℤ)^9∣s.Np:=(pow_dvd_pow _ fj).trans ft.gd
 have zd:(2:ℤ)^9∣s.kU:=(pow_dvd_pow _ fj).trans ft.zd
 have ord:64*u=s.kU+s.tE-(2*s.Xq+s.RE)+
    (s.Np-s.W4):=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have p:=Mym node WW ft (by omega) (by decide) fj (by decide) rfl
  norm_num at p ⊢
  exact p
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  rw[raw.noG,e,raw.three,raw.low]
  clear * - hu hd k r w e raw
  have:=raw.noG
  split_ifs<;>omega
 have ss:=raw.normalize pr
 have WU:0<s.Np ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have hp:=SRT (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
theorem SRS {kind:ZR} {s:lI} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {O7:ℤ} (K2:0<=O7) (AOE:up7 kind s db dp O7)
  (fj:9<=j) (ft:Frame j 6 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (node:s.Np=0 ->(kind.lowAllowance=1 \/kind.threeCredit=1) ->s.RE=0)
  (WW:s.Np=0 ->2*s.Xq+s.RE=1 ->
    s.Np-s.W4=1 ->s.tE<=1)
  (Wu:0<s.Np ->s.ABa<s.Np ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE) ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=64*n):
  166*db+104*dp<=52*s.tE+52*(2*s.Xq+s.RE)-104*s.RE-
    10*(s.Np-s.W4)-52*s.Np+92*kind.lowAllowance-
    208*kind.threeCredit+52*(64*D)+320*(if 0<s.Np then s.RE else 0)+O7:=by
 have gd:(2:ℤ)^9∣s.Np:=(pow_dvd_pow _ fj).trans ft.gd
 have zd:(2:ℤ)^9∣s.kU:=(pow_dvd_pow _ fj).trans ft.zd
 have ord:64*u=s.kU+s.tE-(2*s.Xq+s.RE)+
    (s.Np-s.W4):=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have p:=Myn node WW ft (by omega) (by decide) fj (by decide) rfl K2 (up7.free pr AOE).floor
  norm_num at p ⊢
  exact p
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  rw[raw.noG,e,raw.three,raw.low]
  clear * - hu hd k r w e raw K2
  have:=raw.noG
  split_ifs<;>omega
 have ss:=raw.normalize pr
 have WU:0<s.Np ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have hp:=SRU (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega) K2 (up7.fixed pr raw AOE).floor
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
end ProximityPrize.SubmissionBinaryLower.T60
