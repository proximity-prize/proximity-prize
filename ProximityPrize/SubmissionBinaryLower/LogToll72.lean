import ProximityPrize.SubmissionBinaryLower.LogRate72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

private theorem K2 {kind:ZR} {s:lI}
 (pr:AIk kind s)
 (gz:s.Np=0) (r:2*s.Xq+s.RE=1)
 (k:s.tE=0) (w:s.Np-s.W4=0)
 (i:kind.lowAllowance=0):2≤s.middle:=by
 have h0:=pr.uiX
 have h1:=pr.A0I
 have h2:=pr.Zd
 have h3:=pr.A1c
 have h4:=pr.AmH
 have h5:=pr.A1b
 have h6:=pr.Cfw
 have h7:=pr.BJv
 have h8:=pr.CCq
 have h9:=pr.Cwn
 have TD:=pr.Epa
 have Qr:=pr.DO5
 have UJ:=pr.BmB
 clear * - h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 TD Qr UJ gz r k w i
 omega

theorem SOZ {kind:ZR} {s:lI} {db dp dt b u n D h:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (mid:AZh kind.lowAllowance kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading)
  (nd:u=0→0<n→n-n%2≤D)
  (dbn:0≤db)
  (MO:∀ l:ℤ,l≤s.middle→
    l-(l-(s.Np-s.W4))%2≤h∧
    (0<u→2*s.Xq+s.RE+kind.lowAllowance<2*s.Np→
     min (min (l+u-1) (l+s.Np-(2*s.Xq+s.RE+kind.lowAllowance)/2-1))
       (2*(2*s.Xq+s.RE)-s.RE-s.leading)≤h)):
  let k:=s.tE
  let e:=s.RE
  let r:=2*s.Xq+e
  let g:=s.Np
  let w:=g-s.W4
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  27*db+16*dp-32*dt≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have ok:=SO4 ft mid nd (h:=h) (by
   have lm:=MO _ pr.Avg
   refine ⟨lm.1,?_,?_⟩
   ·intro gz r k w i
    have pp:=(MO 2 (K2 pr gz r k w i)).1
    rw[w] at pp
    exact pp
   ·intro up rg
    have pp:=lm.2 up rg
    clear * - pp
    omega)
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.RA pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have an:=ft.an
  have lm:=raw.middle
  have hh:=(MO _ (le_of_eq lm.symm)).1
  clear * - k r w e ou zd hd gg lo three an lm hh dbn
  omega
 clear * - ok;omega

theorem OHt {kind:ZR} {s:lI}
 {b u n D χ h:ℤ} (pr:AIk kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
   (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
   s.Np s.leading s.kU u n D)
 (mid:AZh kind.lowAllowance kind.threeCredit s.tE
   (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
   s.Np s.leading)
 (tw:(s.RE+u)%8≤1)
 (nd:u=0→0<n→0<s.Np→n-n%2≤D∧(D+s.RE≤0∨8∣D+2*s.RE))
 (Wu:u=0→0<n→0<s.Np→(n+s.RE)%8≤1)
 (AA0:0<s.Np→
   2*s.Xq+s.RE+kind.lowAllowance<2*s.Np→
   (s.Np-s.W4)+(2*s.Xq+s.RE)<s.leading+2*s.Np→
   u=0∧0<n∧(s.leading+2*s.Np-(s.Np-s.W4)-
     (2*s.Xq+s.RE)≤n∨
     2*s.Np-(2*s.Xq+s.RE)-kind.lowAllowance≤2*n))
 (source:s.Np=0→s.RE=1→kind.lowAllowance+kind.threeCredit=0)
 (Qw:s.Np=0→s.Np-s.W4≤0∨1≤kind.lowAllowance∨2≤s.leading)
 (node:0<s.Np→kind.lowAllowance≤s.RE)
 (MO:∀ l:ℤ,l≤s.middle→
   l-(l-(s.Np-s.W4))%2≤h∧
   (0<u→2*s.Xq+s.RE+kind.lowAllowance<2*s.Np→
    min (min (l+u-1) (l+s.Np-(2*s.Xq+s.RE+kind.lowAllowance)/2-1))
      (2*(2*s.Xq+s.RE)-s.RE-s.leading)≤h))
 (AV0:HRi (2*s.Xq+s.RE) s.RE
   (s.Np-s.W4) s.Np s.leading s.kU
   s.middle s.AOs s.ABa u n D h∨
   HSI (2*s.Xq+s.RE) s.RE
    (s.Np-s.W4) s.Np s.leading s.kU
    s.middle s.AOs s.ABa u n D χ h):
 0≤7*s.tE+7*(2*s.Xq+s.RE)-6*s.RE-
   3*(s.Np-s.W4)-7*s.Np+48*kind.lowAllowance-
   8*b-20*kind.threeCredit+7*D+3*h+35*s.kU:=by
 have fp:=pr.A0I
 have sp:=pr.Zd
 have bb:=pr.AmH
 have lo:=pr.uiX
 have initial:=pr.A1c
 have MG:2*s.ABa≤2*s.Xq+s.RE+kind.lowAllowance:=by
  clear * - sp bb lo
  omega
 have mass:s.middle+s.leading-s.AUI+4*s.ABa=2*(2*s.Xq+s.RE):=by
  clear * - fp sp bb
  omega
 have one (gz:s.Np=0) (r:2*s.Xq+s.RE=1)
    (k:s.tE=0) (w:s.Np-s.W4=0) (i:kind.lowAllowance=0):2≤h:=by
  have b:=(MO 2 (K2 pr gz r k w i)).1
  rw[w] at b
  exact b
 have three (v:kind.threeCredit=1):s.leading=1∧2≤s.middle:=by
  have e:kind=.three:=by cases kind<;>simp_all [ZR.threeCredit]
  exact ⟨pr.CWL e,pr.DPA e⟩
 exact OJ1 ft mid pr.Avg (MO _ pr.Avg).1 (MO _ le_rfl).1
   one (MO _ le_rfl).2 tw nd Wu AA0 source Qw node three pr.AmB
   pr.A1b MG mass (by clear * - initial;omega) (by clear * - initial;omega) AV0
end ProximityPrize.SubmissionBinaryLower.T60
