import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 9000000
namespace ProximityPrize.SubmissionBinaryLower.ScoutE8Rates78
open T60
def e8Cr (i v e g a : ℤ) : ℤ :=
 if 0 < g/\e=1/\0 < a/\i=0/\v=0 then 1 else 0
def e8Mk (b k r w g a : ℤ) : ℤ :=
 if b=1/\k=6/\r=7/\w=13/\g=8/\a=4 then 1 else 0
def e8Pu (i v k r e w g a : ℤ) : ℤ :=
 if i=0/\v=0/\k=7/\r=7/\e=1/\w=12/\g=8/\a=3 then 1 else 0
def e8Ou (k r e g a : ℤ) : ℤ :=
 if k=7/\r=6/\e=0/\g=8/\a=1 then 1 else 0
def e8M3 (b k r w g a : ℤ) : ℤ :=
 if b=1/\k=6/\r=5/\w=11/\g=8/\a=0 then 1 else 0
def e8J8 (e g : ℤ) : ℤ :=
 if 0 < g then e else 0
theorem e8SiteBudget_m3 {i b v k r e w g a z u n D : ℤ}
    (ft:EFrame false 3 2 i b v k r e w g a z u n D) :
    let mk:=e8Mk b k r w g a
    let pu:=e8Pu i v k r e w g a
    let ou:=e8Ou k r e g a
    let m3:=e8M3 b k r w g a
    0<=mk/\0<=pu/\0<=ou/\0<=m3 /\
      4 * mk + 2 * pu<=a - a % 2 /\
      4 * v - 3 * i + b + mk + 2 * pu + 3 * ou + 3 * m3<=2 * k - w:=by
  intro mk pu ou m3
  have ii:=ft.st.ii;have bi:=ft.st.bi;have vn:=ft.st.vn
  have iv:=ft.st.iv;have ss:=ft.st.so;have an:=ft.an
  have outerBound (hk:k=7) (hr:r=6) (he:e=0) (hg:g=8) (ha:a=1) :
      w<=11/\v=0:=by
    rcases ft.cases with ⟨h0,_⟩ | ⟨_,_,hv,far | near | large⟩
    ·omega
    · have hvn:v ≠ 1:=by intro h;have:=hv h;omega
      omega
    · have hvn:v ≠ 1:=by intro h;have:=hv h;omega
      omega
    · have hvn:v ≠ 1:=by intro h;have:=hv h;omega
      omega
  have hou:e8Ou k r e g a=0\/(e8Ou k r e g a=1/\k=7/\r=6/\e=0/\g=8/\a=1/\w<=11/\v=0):=by
    unfold e8Ou;split_ifs with h
    · have ho:=outerBound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      exact Or.inr ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,ho.1,ho.2⟩
    ·exact Or.inl rfl
  dsimp only [mk,pu,ou,m3,e8Mk,e8Pu,e8M3]
  rcases hou with hou0 | ⟨hou1,hk7,hr6,he0,hg8,ha1,hw11,hv0⟩
  ·rw [hou0];split <;> split <;> split <;> omega
  ·rw [hou1];split <;> split <;> split <;> omega
private theorem e8_indicators_g0 {i b v k r e w a : ℤ} :
  e8J8 e 0=0/\e8Cr i v e 0 a=0/\e8Mk b k r w 0 a=0 /\
  e8Pu i v k r e w 0 a=0/\e8Ou k r e 0 a=0/\e8M3 b k r w 0 a=0:=by
 simp [e8J8,e8Cr,e8Mk,e8Pu,e8Ou,e8M3]
private theorem e8_indicators_ne8 {i b v k r e w g a : ℤ} (hne:g ≠ 8) :
  e8Mk b k r w g a=0/\e8Pu i v k r e w g a=0 /\
  e8Ou k r e g a=0/\e8M3 b k r w g a=0:=by
 simp [e8Mk,e8Pu,e8Ou,e8M3,hne]
private theorem e8_ou_split (k r e a : ℤ) :
  (e8Ou k r e 8 a=1/\k=7/\r=6/\e=0/\a=1) \/
  (e8Ou k r e 8 a=0/\(k ≠ 7\/r ≠ 6\/e ≠ 0\/a ≠ 1)):=by
 unfold e8Ou;split_ifs with h
 ·exact Or.inl ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
 ·exact Or.inr ⟨rfl,by omega⟩
private theorem e8_m3_split (b k r w a : ℤ) :
  (e8M3 b k r w 8 a=1/\b=1/\k=6/\r=5/\w=11/\a=0) \/
  (e8M3 b k r w 8 a=0/\(b ≠ 1\/k ≠ 6\/r ≠ 5\/w ≠ 11\/a ≠ 0)):=by
 unfold e8M3;split_ifs with h
 ·exact Or.inl ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
 ·exact Or.inr ⟨rfl,by omega⟩
private theorem e8_mk_split (b k r w a : ℤ) :
  (e8Mk b k r w 8 a=1/\b=1/\k=6/\r=7/\w=13/\a=4) \/
  (e8Mk b k r w 8 a=0/\(b ≠ 1\/k ≠ 6\/r ≠ 7\/w ≠ 13\/a ≠ 4)):=by
 unfold e8Mk;split_ifs with h
 ·exact Or.inl ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
 ·exact Or.inr ⟨rfl,by omega⟩
private theorem e8_pu_split (i v k r e w a : ℤ) :
  (e8Pu i v k r e w 8 a=1/\i=0/\v=0/\k=7/\r=7/\e=1/\w=12/\a=3) \/
  (e8Pu i v k r e w 8 a=0/\(i ≠ 0\/v ≠ 0\/k ≠ 7\/r ≠ 7\/e ≠ 1\/w ≠ 12\/a ≠ 3)):=by
 unfold e8Pu;split_ifs with h
 ·exact Or.inl ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
 ·exact Or.inr ⟨rfl,by omega⟩
set_option maxHeartbeats 1200000
theorem scout_e8_rate1 {i b v k r e w g a z u n D : ℤ}
    (ft:EFrame false 3 2 i b v k r e w g a z u n D)
    (kCut:a + 2 * g - 2 * w<=k\/r - 2 * w<=2 * k)
    (g0v1:g=0->v=1->(k=1 - 2 * w\/2 + r - 2 * w<=2 * k))
    (no11 : ¬(g=0/\r=1/\w=1))
    (ww69:g=8->8<=r->w<=r + 4 + i)
    (g0_ie:g=0->i + e<=1)
    (ii69:0 < g->i<=e)
    (wGuard:2 * w<=r + 2 * i\/w + e<=r + g + i)
    (g0Guard:g=0->w<=0\/1<=i\/2<=a) :
    0<=112 * i - 112 * b - 224 * v + 66 * k + 46 * r - 112 * e - 46 * w - 22 * g +
        22 * (4 * D) + 13 * (g - g % 16) +
        144 * e8J8 e g - 48 * e8Cr i v e g a + 112 * e8Mk b k r w g a +
        48 * e8Pu i v k r e w g a + 32 * e8Ou k r e g a + 112 * e8M3 b k r w g a:=by
  have hi:=ft.st.ii;have bi:=ft.st.bi;have bn:=ft.st.bn
  have vn:=ft.st.vn;have iv:=ft.st.iv
  have en:=ft.st.en;have eu:=ft.st.eu;have er:=ft.st.er;have rn:=ft.st.rn
  have kl:=ft.st.k;have so:=ft.st.so
  have an:=ft.an;have zn:=ft.zn
  have gd:=ft.gd;have zd:=ft.zd;have ord:=ft.ord;have lo:=ft.lo
  have hcases:=ft.cases
  clear ft
  rcases gd with ⟨qg,hqg⟩;rcases zd with ⟨qz,hqz⟩
  rcases hcases with ⟨hg0,hw1,hw2,hv1,hd⟩ | ⟨hg4,hz0,hve,hpos⟩
  · subst hg0
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := e8_indicators_g0 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (a:=a)
    rw [h1,h2,h3,h4,h5,h6]
    have hie:=g0_ie rfl;have hgg:=g0Guard rfl
    have hno:r ≠ 1\/w ≠ 1:=by by_contra h;exact no11 ⟨rfl,by omega,by omega⟩
    clear g0_ie g0Guard ww69 ii69 no11 h1 h2 h3 h4 h5 h6
    by_cases hv:v=1
    · obtain ⟨hr2,hw0,hwk⟩ := hv1 hv
      have hgv:=g0v1 rfl hv;clear g0v1 hv1
      by_cases hw:w < 0
      ·have:=hwk hw;lia
      ·lia
    · clear g0v1 hv1
      have hv0:v=0:=by omega
      subst hv0
      by_cases hw:w < 0
      ·have:=hw2 hw;lia
      · rcases (by omega:i=0\/i=1) with hi0 | hi1 <;>
        rcases (by omega:b=0\/b=1) with hb0 | hb1 <;>
        rcases (by omega:e=0\/e=1) with he0 | he1 <;>
        rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> lia
  · have hJ:e8J8 e g=e:=by unfold e8J8;split_ifs <;> omega
    have hCr:e8Cr i v e g a=0\/(e8Cr i v e g a=1/\e=1/\0 < a/\i=0/\v=0):=by
      unfold e8Cr;split_ifs with h
      ·exact Or.inr ⟨rfl,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
      ·exact Or.inl rfl
    have h1:=ii69 (by omega)
    rw [hJ];clear hJ g0_ie g0Guard g0v1 no11 ii69
    by_cases hg8:g=8
    · subst hg8
      have hMk0:0<=e8Mk b k r w 8 a:=by unfold e8Mk;split_ifs <;> omega
      have hOu0:0<=e8Ou k r e 8 a:=by unfold e8Ou;split_ifs <;> omega
      have hM30:0<=e8M3 b k r w 8 a:=by unfold e8M3;split_ifs <;> omega
      have hPu0:0<=e8Pu i v k r e w 8 a:=by unfold e8Pu;split_ifs <;> omega
      have hww:(8<=r/\w<=r + 4 + i)\/r < 8:=by
        by_cases hr8:8<=r;exact Or.inl ⟨hr8,ww69 rfl hr8⟩;exact Or.inr (by omega)
      clear ww69
      rcases hCr with hcr0 | ⟨hcr1,he1,ha0,hi0,hv0⟩
      · rw [hcr0]
        rcases hpos with far | near | large
        · skip
          rcases (by omega:v=0\/v=1) with hv0 | hv1
          ·lia
          ·have:=hve hv1;lia
        · dsimp only [cond] at near
          clear hww
          rcases (by omega:v=0\/v=1) with hv0 | hv1
          ·lia
          ·have:=hve hv1;lia
        · skip
          rcases (by omega:v=0\/v=1) with hv0 | hv1
          · rcases e8_ou_split k r e a with ⟨hou1,hk7,hr6,he0,ha1⟩ | ⟨hou0,houN⟩
            ·rw [hou1];omega
            · rw [hou0]
              rcases e8_mk_split b k r w a with ⟨hmk1,hb1,hk6,hr7,hw13,ha4⟩ | ⟨hmk0,hmkN⟩
              ·rw [hmk1];omega
              · rw [hmk0]
                rcases e8_m3_split b k r w a with ⟨hm31,hb1,hk6,hr5,hw11,ha0⟩ | ⟨hm30,hm3N⟩
                ·rw [hm31];omega
                · rw [hm30]
                  rcases (by omega:i=0\/i=1) with hi0 | hi1 <;>
                  rcases (by omega:b=0\/b=1) with hb0 | hb1 <;>
                  rcases (by omega:e=0\/e=1) with he0 | he1 <;>
                  rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> (first | omega | lia)
          ·have:=hve hv1;lia
      · rw [hcr1]
        rcases hpos with far | near | large
        ·lia
        · dsimp only [cond] at near
          clear hww;lia
        · skip
          rcases e8_pu_split i v k r e w a with ⟨hpu1,hi0',hv0',hk7,hr7,he1',hw12,ha3⟩ | ⟨hpu0,hpuN⟩
          ·rw [hpu1];omega
          ·rw [hpu0];lia
    · obtain ⟨hmk0,hpu0,hou0,hm30⟩ := e8_indicators_ne8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (a:=a) hg8
      rw [hmk0,hpu0,hou0,hm30]
      clear ww69
      have hg16:16<=g:=by omega
      rcases hCr with hcr0 | ⟨hcr1,he1,ha0,hi0,hv0⟩
      · rw [hcr0]
        rcases hpos with far | near | large
        · skip
          rcases (by omega:v=0\/v=1) with hv0 | hv1
          · rcases (by omega:g % 16=0\/g % 16=8) with hgm | hgm <;>
            rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> omega
          ·have:=hve hv1;lia
        · dsimp only [cond] at near
          rcases (by omega:v=0\/v=1) with hv0 | hv1
          ·lia
          ·have:=hve hv1;lia
        · skip
          rcases (by omega:v=0\/v=1) with hv0 | hv1
          · rcases (by omega:240<=g\/g=16\/g=24\/g=32\/g=40\/g=48\/g=56\/g=64\/g=72\/g=80\/g=88\/g=96\/g=104\/g=112\/g=120\/g=128\/g=136\/g=144\/g=152\/g=160\/g=168\/g=176\/g=184\/g=192\/g=200\/g=208\/g=216\/g=224\/g=232)
              with hbig | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases (by omega:g % 16=0\/g % 16=8) with hgm | hgm <;>
              rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> omega
            all_goals (rcases (by omega:i=0\/i=1) with hi0 | hi1 <;>
              rcases (by omega:e=0\/e=1) with he0 | he1 <;>
              rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> (first | omega | lia))
          ·have:=hve hv1;lia
      · rw [hcr1]
        rcases hpos with far | near | large
        ·lia
        · dsimp only [cond] at near
          lia
        · skip
          rcases (by omega:240<=g\/g=16\/g=24\/g=32\/g=40\/g=48\/g=56\/g=64\/g=72\/g=80\/g=88\/g=96\/g=104\/g=112\/g=120\/g=128\/g=136\/g=144\/g=152\/g=160\/g=168\/g=176\/g=184\/g=192\/g=200\/g=208\/g=216\/g=224\/g=232)
            with hbig | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases (by omega:g % 16=0\/g % 16=8) with hgm | hgm <;>
            rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> omega
          all_goals (rcases (by omega:u % 2=0\/u % 2=1) with hu | hu <;> (first | omega | lia))
end ProximityPrize.SubmissionBinaryLower.ScoutE8Rates78
namespace ProximityPrize.SubmissionBinaryLower.ScoutE8Rates78
open T60 Int.Internal.Linear CutSumF
set_option maxRecDepth 5000
set_option maxHeartbeats 24000000
private def cutR78x0x0F:List Formula:=[(_p _v13),(_p (_a (_m (-1) _v10) _v13)),(_p _v10),(_p _v17),(_p (_a (_a (_m (-1) _v13) (_m (-1) _v17)) (_n 1))),(_p _v11),(_p (_a (_m (-1) _v11) (_n 1))),(_p (_a (_a _v15 (_m (-1) _v11)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v15) _v11) (_m 2 _v0))),(_p _v15),(_p (_a _v14 _v13)),(_p (_a (_a (_a (_a (_m (-4) _v17) (_m 3 _v13)) (_m (-1) _v10)) (_m 2 _v14)) (_m (-1) _v18))),(_p _v9),(_p _v19),(_p (_a _v12 (_m (-8) _v2))),(_p (_a (_m (-1) _v12) (_m 8 _v2))),(_p (_a _v19 (_m (-8) _v3))),(_p (_a (_m (-1) _v19) (_m 8 _v3))),(_p (_a (_a (_a (_a (_m 4 _v16) (_m (-1) _v19)) (_m (-1) _v14)) _v15) (_m (-1) _v18))),(_p (_a (_a (_a (_a (_m (-4) _v16) _v19) _v14) (_m (-1) _v15)) _v18)),(_p _v12),(_p (_m (-1) _v12)),(_p (_a (_a (_m (-1) _v18) _v15) _v13)),(_al (_p _v18) (_p (_a _v18 _v14))),(_al (_al (_p (_a (_n (-2)) _v17)) (_p (_m (-1) _v17))) (_bo (_p (_a _v15 (_n (-2)))) (_bo (_p (_m (-1) _v18)) (_al (_p _v18) (_p (_a (_a (_n (-1)) _v18) _v14)))))),(_al (_p (_a (_a (_a _v14 (_m (-1) _v15)) _v18) (_m 4 _v4))) (_p (_a (_a (_a (_m (-1) _v14) _v15) (_m (-1) _v18)) (_m 4 _v4)))),(_p (_a _v12 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v12) (_m 16 _v1)) (_n 8))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-8) _v13)) (_m 4 _v10)) (_m 7 _v17)) (_m (-3) _v14)) (_m (-2) _v15)) (_m 3 _v11)) (_m 2 _v18)) _v12) (_m (-4) _v4)) (_m (-16) _v1)) (_m (-3) _v6)) (_m (-2) _v8)) (_m (-1) _v7)) (_m (-3) _v5))),(_p _v6),(_p (_m (-1) _v6)),(_p _v8),(_p (_m (-1) _v8)),(_p _v7),(_p (_m (-1) _v7)),(_p _v5),(_p (_m (-1) _v5))]
private def cutR78x0x0U:UProof:=(_J 25 (_J 24 (_J 24 (_W 4357216) (_C 1 (-1) (_W 37859778727) (_C 0 (-1) (_W 1114865702) (_C 14 0 (_C 13 0 (_W 0x8424440d1290849408609e5656d21) (_C 15 1 (_C 11 0 (_W 0x960d12908494080521009e103f29) (_C 18 1 (_W 0x8504c40d129084940805409e32d29) (_C 10 0 (_W 0x1281050d12908494080525009e42e) (_C 16 0 (_W 0x390029096e1812628ab) (_E (_s _v16 (_m 2 _v3)) 0 (_W 0x392029096e1218628ab) (_W 5876370232155139)))))) (_W 0x94a48d1290849408609e585211521))) (_C 0 0 (_C 16 0 (_W 0x428b48d129084940815422c2e2c4848) (_E (_s _v16 (_m 2 _v3)) 0 (_W 0x2149a468948424a040aa114944f2c4848) (_W 0xe60d1290849408112d010908ae52249))) (_W 0x10a1a25210928100a42013c600c29)))))) (_C 1 (-1) (_W 37861875879) (_W 0x8d10929084940805409e4292a2868))) (_J 23 (_C 1 (-1) (_W 37859778727) (_C 14 (-1) (_C 10 0 (_W 0x128881a2521092810c13c1902292c) (_C 0 0 (_C 0 (-1) (_W 1115652134) (_C 11 0 (_W 0x42a6d10a293921412924a5227d404243fe9) (_C 16 (-1) (_W 0xa504872104108403) (_E (_s _v16 (_m 2 _v3)) (-1) (_W 0xa58487204a108403) (_W 0x292009014970946228ab))))) (_W 0x1cada2145272428252494a44fa80a48cce9))) (_C 16 (-1) (_W 0x8d048da21452724282524d4a52624d405854e9) (_E (_s _v16 (_m 2 _v3)) (-1) (_W 0x8d148da21452724282524d4a524a65405854e9) (_C 14 0 (_C 0 (-1) (_W 1115914278) (_C 13 0 (_W 0x1088848ca1a2521092810c2121a5656d21) (_W 0x1680b081a2521092810c13c60092a29))) (_J 24 (_J 24 (_W 4357216) (_W 0xa58d129084940815200772c4828)) (_W 0x395b4428a4e48504a48880a48486d6054e808))))))) (_E (_s _v14 (_m 1 _v0)) (-5) (_W 0xc4f494c4f4141494a45fab288908e969) (_C 1 (-1) (_W 37860827303) (_C 11 0 (_W 0xf44d2e92989e82a2909289ed2582a828) (_C 13 0 (_C 14 0 (_C 0 (-1) (_W 1115914278) (_C 16 (-1) (_W 0x11a22da41452724282524d4a52624d6054e808) (_E (_s _v16 (_m 2 _v3)) (-1) (_W 0x11a42da41452724282524d4a524a656054e808) (_W 0x29210505013e128c6902)))) (_J 24 (_J 24 (_W 4357216) (_W 0xa50d229084940815200772c4828)) (_J 43 (_W 0x94856d20a29392141292129227d6054e808) (_W 0x864d2e92989e82a282a289ed9d22a828)))) (_C 10 0 (_W 0x6a008cd2e92989e82a2909289ed255d24) (_C 0 (-1) (_W 1115914278) (_C 18 0 (_W 0x5a024188d22908494082920de009aa49) (_C 14 (-1) (_W 72576858990763) (_W 0x10909691a4521092810c13c60092a29)))))))))))
private theorem cutR78x0x0 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x0x0F):False:=
 _goL 32 7 ctx cutR78x0x0F cutR78x0x0U 37 h (by decide +kernel)
private def cutR78x0x1F:List Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v18),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v18)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v12)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v16) _v12) (_m 2 _v0))),(_p _v16),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v18) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v19))),(_p _v10),(_p _v20),(_p (_a _v13 (_m (-8) _v2))),(_p (_a (_m (-1) _v13) (_m 8 _v2))),(_p (_a _v20 (_m (-8) _v4))),(_p (_a (_m (-1) _v20) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v17) (_m (-1) _v20)) (_m (-1) _v15)) _v16) (_m (-1) _v19))),(_p (_a (_a (_a (_a (_m (-4) _v17) _v20) _v15) (_m (-1) _v16)) _v19)),(_p (_a (_a _v5 _v17) (_m (-2) _v3))),(_p (_a _v13 (_n (-4)))),(_p _v20),(_p (_m (-1) _v20)),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_m (-1) _v13) _v16)),(_al (_p (_a (_a (_m (-2) _v13) _v19) _v16)) (_p (_a (_a (_m (-2) _v13) _v14) _v16))),(_al (_p (_a (_m (-5) _v13) (_m 4 _v16))) (_p (_a (_a (_m (-2) _v13) _v19) _v16))),(_al (_p (_a (_a (_m (-1) _v19) _v16) _v14)) (_bo (_p (_a (_a (_a _v19 (_m (-2) _v13)) (_m (-1) _v10)) _v16)) (_p (_a (_a (_a (_m (-1) _v19) (_m 2 _v13)) _v10) (_m (-1) _v16))))),(_p (_a (_a (_m (-1) _v19) (_m 2 _v16)) _v14)),(_al (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_p (_a (_n 7) (_m (-1) _v16)))) (_p (_a (_a (_a (_m (-1) _v19) _v16) (_n 4)) _v14))),(_p (_a _v13 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v1)) (_n 8))),(_p (_a _v17 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v3)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-8) _v14)) (_m 4 _v11)) (_m 7 _v18)) (_m (-3) _v15)) (_m (-2) _v16)) _v12) (_m 2 _v19)) _v13) (_m (-4) _v5)) (_m (-16) _v1)) (_m (-3) _v7)) (_m (-2) _v9)) (_m (-1) _v8)) (_m (-3) _v6))),(_p _v7),(_al (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-7)) _v15)) (_p (_a (_n 5) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-14)) _v19)) (_p (_a (_n 12) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-5)) _v10)) (_p (_a (_n 3) (_m (-1) _v10))))))))) (_p (_a _v7 (_n (-1))))),(_p _v9),(_al (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v18)) (_p (_a (_n (-1)) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-13)) _v19)) (_p (_a (_n 11) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-4)) _v10)) (_p (_a (_n 2) (_m (-1) _v10))))))))))) (_p (_a _v9 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))))))) (_p (_a _v8 (_n (-1))))),(_p _v6),(_al (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-7)) _v15)) (_p (_a (_n 5) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-6)) _v16)) (_p (_a (_n 4) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-12)) _v19)) (_p (_a (_n 10) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10))))))))) (_p (_a _v6 (_n (-1)))))]
private def cutR78x0x1U:UProof:=(_J 28 (_J 27 (_J 26 (_C 1 (-1) (_W 4846317301935) (_C 2 0 (_W 7675465855) (_W 0x1771d1d1c91a27432168e5a4172d51641532728a8050))) (_C 1 (-1) (_W 4846317301935) (_W 0xad18909498808cd0962464472c090a69))) (_C 1 (-1) (_W 4846317301935) (_C 2 0 (_W 7675465855) (_C 0 3 (_W 0x42324f82b9426) (_J 24 (_J 24 (_W 4357216) (_W 0x62e2425262023242c617911caca46d00)) (_W 0x3171212931011921631e4472b2a0a6828)))))) (_C 1 (-1) (_W 4846451519663) (_C 1 0 (_J 30 (_J 30 (_J 30 (_W 37863952631) (_C 2 0 (_W 7677563007) (_W 981517987959))) (_C 2 0 (_W 7677563007) (_W 31408626430071))) (_C 2 0 (_W 7677563007) (_C 0 3 (_W 0x42325782b9426) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0xe4015e92989e8281a250fc6144816b690ba808) (_W 0x72034a42125020869409200fc6529))) (_C 3 0 (_W 0xe4815e92989e8281a250fc2c28902d6d42a828) (_C 18 0 (_W 0x4a32434a421250208709200fc6529) (_C 5 (-1) (_C 6 0 (_C 7 0 (_C 10 5 (_W 0xb5649d12a33e3969290849408183fe82a0a0517c095524030) (_C 15 8 (_W 0x2d024812194344b9049040a0e890a) (_C 17 3 (_W 0x390d1bca42125004905f490c0e0d524030) (_W 0x2143b948424a009216e2a4828ce1aa4888)))) (_W 0x31b1b12129411921251e4472b2a0a6828)) (_W 0x18c887e12931011921251e4472b2a0a6828)) (_W 0x3971b12129310141250672b2a0a6828)))))))) (_W 0xad38909498808cc18664472c090a6828))))
private theorem cutR78x0x1 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x0x1F):False:=
 _goL 32 7 ctx cutR78x0x1F cutR78x0x1U 44 h (by decide +kernel)
private def cutR78x0x2F:List Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v19),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v19)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v17 (_m (-1) _v12)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v17) _v12) (_m 2 _v0))),(_p _v17),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v19) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v20))),(_p _v10),(_p _v21),(_p (_a _v13 (_m (-8) _v2))),(_p (_a (_m (-1) _v13) (_m 8 _v2))),(_p (_a _v21 (_m (-8) _v4))),(_p (_a (_m (-1) _v21) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v18) (_m (-1) _v21)) (_m (-1) _v15)) _v17) (_m (-1) _v20))),(_p (_a (_a (_a (_a (_m (-4) _v18) _v21) _v15) (_m (-1) _v17)) _v20)),(_p (_a _v13 (_n (-4)))),(_p _v21),(_p (_m (-1) _v21)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_a _v15 (_m (-1) _v17)) _v20)),(_p (_a (_a (_m (-1) _v15) _v17) (_m (-1) _v20))),(_p (_a (_m (-2) _v3) _v5)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_p (_a _v17 (_n (-2))))),(_p _v18),(_p (_m (-1) _v18)),(_p (_a (_n (-1)) _v16)),(_al (_p (_a (_a (_a (_a (_m (-1) _v10) (_m (-2) _v13)) _v20) _v17) (_m 4 _v16))) (_p (_a (_a (_a (_m (-2) _v13) _v17) _v14) (_m 8 _v16)))),(_p (_a _v13 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v1)) (_n 8))),(_p (_a _v16 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v16) (_m 2 _v3)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-8) _v14)) (_m 4 _v11)) (_m 7 _v19)) (_m (-3) _v15)) (_m (-2) _v17)) _v12) (_m 2 _v20)) _v13) (_m (-4) _v5)) (_m (-16) _v1)) (_m (-3) _v7)) (_m (-2) _v9)) (_m (-1) _v8)) (_m (-3) _v6))),(_p _v7),(_al (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-7)) _v15)) (_p (_a (_n 5) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-14)) _v20)) (_p (_a (_n 12) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-5)) _v10)) (_p (_a (_n 3) (_m (-1) _v10))))))))) (_p (_a _v7 (_n (-1))))),(_p _v9),(_al (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-13)) _v20)) (_p (_a (_n 11) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-4)) _v10)) (_p (_a (_n 2) (_m (-1) _v10))))))))))) (_p (_a _v9 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))))))) (_p (_a _v8 (_n (-1))))),(_p _v6),(_al (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-7)) _v15)) (_p (_a (_n 5) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-6)) _v17)) (_p (_a (_n 4) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-12)) _v20)) (_p (_a (_n 10) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10))))))))) (_p (_a _v6 (_n (-1)))))]
private def cutR78x0x2U:UProof:=(_C 1 (-1) (_W 4846317367463) (_J 31 (_C 3 0 (_C 2 0 (_W 7678607487) (_W 0x469948424a0092122402b8480304109)) (_W 0x11a1b4428a4e485048cb0c1a0519c22a005499d00)) (_C 1 0 (_C 0 (-1) (_W 1117224998) (_C 3 0 (_C 2 0 (_W 7680704639) (_W 0x29e38ba9d25313d050f44a5b02802b8126c292809a9)) (_W 0x9d08be92989e82a2e0a00ded212542a828))) (_W 0x2be3a2231214488441d32c3a011bc08d5448509028))))
private theorem cutR78x0x2 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x0x2F):False:=
 _goL 32 7 ctx cutR78x0x2F cutR78x0x2U 45 h (by decide +kernel)
private def cutR78x0x3F:List Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v18),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v18)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v12)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v16) _v12) (_m 2 _v0))),(_p _v16),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v18) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v19))),(_p _v10),(_p _v20),(_p (_a _v13 (_m (-8) _v2))),(_p (_a (_m (-1) _v13) (_m 8 _v2))),(_p (_a _v20 (_m (-8) _v4))),(_p (_a (_m (-1) _v20) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v17) (_m (-1) _v20)) (_m (-1) _v15)) _v16) (_m (-1) _v19))),(_p (_a (_a (_a (_a (_m (-4) _v17) _v20) _v15) (_m (-1) _v16)) _v19)),(_p (_a (_a _v5 _v17) (_m (-2) _v3))),(_p (_a _v13 (_n (-4)))),(_p _v20),(_p (_m (-1) _v20)),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_a (_a _v19 (_m (-2) _v13)) (_m (-1) _v10)) _v16)),(_p (_a (_a (_a (_m (-1) _v19) (_m 2 _v13)) _v10) (_m (-1) _v16))),(_p (_a (_a (_a (_m (-1) _v19) (_m 2 _v16)) _v14) (_m (-4) _v18))),(_p (_a (_a (_a (_a (_a (_m (-5) _v19) (_m 4 _v13)) (_m 4 _v16)) (_m (-2) _v12)) (_m 5 _v14)) (_n 2))),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_al (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_p (_a (_n 7) (_m (-1) _v16)))) (_p (_a (_a (_a (_m (-1) _v19) _v16) (_n 4)) _v14))),(_al (_p (_m (-1) _v13)) (_p (_a (_m (-1) _v14) _v12))),(_p (_a _v13 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v1)) (_n 8))),(_p (_a _v17 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v3)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-8) _v14)) (_m 4 _v11)) (_m 7 _v18)) (_m (-3) _v15)) (_m (-2) _v16)) _v12) (_m 2 _v19)) _v13) (_m (-4) _v5)) (_m (-16) _v1)) (_m (-3) _v7)) (_m (-2) _v9)) (_m (-1) _v8)) (_m (-3) _v6))),(_p _v7),(_al (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-7)) _v15)) (_p (_a (_n 5) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-14)) _v19)) (_p (_a (_n 12) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-5)) _v10)) (_p (_a (_n 3) (_m (-1) _v10))))))))) (_p (_a _v7 (_n (-1))))),(_p _v9),(_al (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v18)) (_p (_a (_n (-1)) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-13)) _v19)) (_p (_a (_n 11) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-4)) _v10)) (_p (_a (_n 2) (_m (-1) _v10))))))))))) (_p (_a _v9 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))))))) (_p (_a _v8 (_n (-1))))),(_p _v6),(_al (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-7)) _v15)) (_p (_a (_n 5) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-6)) _v16)) (_p (_a (_n 4) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-12)) _v19)) (_p (_a (_n 10) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10))))))))) (_p (_a _v6 (_n (-1)))))]
private def cutR78x0x3U:UProof:=(_C 1 (-1) (_W 4846317334703) (_C 2 0 (_W 7676514431) (_C 0 2 (_J 44 (_J 44 (_J 44 (_W 144670753) (_C 15 5 (_C 17 2 (_W 0xe48109a29cb82e2020a04d2d251502) (_W 0x2900093e3182b84206b)) (_W 0x943d05f1ca4148424a00925c98c4d0a316544b91f3))) (_J 44 (_J 44 (_W 0x23416894148424a00925490c4d490bc9eae949) (_C 17 2 (_W 0xe40109a29cb82e2020a04d2d251502) (_W 0x2901410e3182b84206b))) (_J 44 (_J 44 (_W 1115978790) (_W 0x11a2521c20ae1207e06b)) (_J 44 (_J 44 (_W 0x29410e12e121206b) (_W 0x4206884b82b848c26)) (_J 44 (_J 44 (_W 0x6282438419c6525206b) (_W 7668166775)) (_J 44 (_W 0x244268b47f134578de9a9686b) (_W 17821799))))))) (_C 15 5 (_C 17 2 (_W 0xe48109a29cb82e2020a04d2d251502) (_W 0x2900093e3182b84206b)) (_W 0x25034168950424a00925490c4d490bc9eae949))) (_C 17 2 (_J 31 (_W 17100975) (_C 11 0 (_C 14 0 (_C 3 0 (_C 0 3 (_W 0x20406815cd0af913cb82e2020a04d2d4902) (_W 0x8101a834828a4e4850483a290fc83442c2020156d23e808)) (_W 0xbd25a0041690b1690222c1a9a1f861512b482808eb6b083008)) (_C 3 0 (_W 0x468050e902034828a4e4850483a292520d10b0808055b43f) (_W 0x274028540d0027d25313d05452115c28902d6d44))) (_C 17 1 (_C 16 7 (_W 0x168c814d14e5c17101050628ab) (_W 0xb42416f494c4f41405128ce144816c291011)) (_C 3 0 (_W 4429672735) (_W 0x2745a068013e92989e82a2908ae144816b6a1051))))) (_J 42 (_J 42 (_J 42 (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_C 1 0 (_W 0x3b40bd1d05313d050146b0021e6144b85088) (_W 0xed08d2231214488441d10d690c3a0fc23a1f8911600)) (_C 1 0 (_W 0xbf8e02962c05834811160d05443a05b332a19c34a8010) (_W 0x5fc7cd44289d16a014268a602a632683f8822804868a91)))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0xbf8e92c580b0690222c1a0a88736601632a19c34a8010) (_W 0x5fc7cd44289d16a014268a602a632683f8822804868a91))) (_C 18 0 (_C 1 0 (_W 0x1da1501596505010928024b70495a4674d4848) (_W 0x24fe588f6639ca2ee39b31c650ef1c9539201c018c94ef1c47591e3111a52a39)) (_C 1 0 (_W 0x33e38260d2d53a4a627a0a028875020d5d4143a339605008) (_W 0xed0120fc88c4851221107442c25a430e847ec8c1600))))) (_J 31 (_W 17100975) (_C 1 0 (_J 38 (_J 38 (_J 38 (_W 143097889) (_W 0x237e58831c093285201084828024a712a558bc921785faaac)) (_J 38 (_J 38 (_W 143671) (_W 0x768150088ed8925446b68be2080b)) (_J 38 (_J 38 (_W 0xed02aad64490a235b477282b) (_W 0x3b40a846358624b511ada2f943f)) (_J 38 (_J 38 (_W 0xed01aa964490a225a477282b) (_W 0x3b412846558624b512aea2f943f)) (_J 38 (_J 38 (_W 37860819215) (_W 980310290551)) (_J 38 (_W 0x2be386abd64894a0a0f5f477888b) (_W 0x2be383a119164896a08a2e22f943f))))))) (_W 0x227e585b1c013282a010829024971124d86c920d85f6aaa49)) (_W 0x1daa50d0109280251706243f084c0a4073)))) (_J 42 (_J 42 (_C 0 3 (_J 40 (_J 40 (_J 40 (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x1da010150a02000402120a0092d842a4828ae3ac) (_W 0xed04d0a291919004028240d600530683f488a094e))) (_J 38 (_J 38 (_C 1 0 (_W 0x5fc7c2c021a2380101602c1a0a8874087e54378599151) (_W 0x15a01b121293101190fc24990fc05412a8969)) (_W 0xa68ca3b8c0fcc51502)) (_J 38 (_J 38 (_W 142099069990) (_W 143671)) (_J 38 (_J 38 (_C 1 0 (_W 0x76864576c4c09f4909686b) (_W 0x15a01b121293101190fc24990fc05412a8969)) (_W 0x10a850d0006010d05004904f2a4828ce1aa49)) (_J 38 (_J 38 (_C 1 0 (_W 37861867791) (_W 0x15a01b121293101190fc24990fc05412a8969)) (_W 980310290551)) (_J 38 (_W 0x1225341fb44f134578de9a9686b) (_C 1 0 (_W 0xcf8e42a1401000300868280248366a2a4828ce1aa49) (_W 0x15a01b121293101190fc24990fc05412a8969)))))))) (_C 1 0 (_W 0x3b40202a1404022020a4092d842a4828ae3aa49) (_W 0x33e3802aa4408950522041eb14041a3d07e0c05934f4c51f1))) (_W 141280)) (_J 40 (_J 40 (_W 0x1020150a4024024a009256b2a4828aed312249) (_W 140515)) (_J 40 (_J 40 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x5fc7c2c021a058011160d054439b30087e543790a8010) (_W 0x12bf2c698f728950ca0f47281504f1d1d3e8662f513c70fde9b48e5ac789e39))) (_C 18 0 (_C 1 0 (_W 0x3b42a038a12005012500496e0d48de44848) (_W 0x12bf2d698f728950ca0f47281504f1d1d27a1d0cc5ea278e2fb48e5ac789e39)) (_W 0x11220402a148424a009256b2a4828aed312249))) (_C 14 0 (_W 0x4a5342521c607e07e902) (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x1da0040202a1404042120a0092d842a4828ae3ac) (_W 0x44fcb0fd78830260640882f006114bac284a4507e2410a55233))) (_J 38 (_J 38 (_W 135479) (_W 0xa68ca3b8c0fcc51502)) (_J 38 (_J 38 (_W 142099069990) (_W 143671)) (_J 38 (_J 38 (_C 1 0 (_W 0x768e4576c4c09f4909686b) (_W 0xed07e5206809280251706243f084c0a4073)) (_W 0xa68420ee309f)) (_J 38 (_J 38 (_C 11 0 (_C 1 0 (_W 37863964943) (_W 0x44fcb0441faf10604c0c8af006114bac284a4507e2410a55233)) (_C 1 0 (_W 37863964943) (_W 0xed08e5206809280251706243f084c0a4073))) (_W 980310290551)) (_J 38 (_W 0x1225341fb44f134578de9a9686b) (_C 11 0 (_C 1 0 (_W 0xcf8e120588542802010868280248366a2a4828ce1ac) (_W 0x44fcb0441faf10604c0c8af006114bac284a4507e2410a55233)) (_C 1 0 (_W 0xad34d09090384309f) (_W 0xed08e5206809280251706243f084c0a4073))))))))) (_C 11 0 (_W 0x1688e880809488908c90d364472c0a0b) (_C 1 0 (_W 0x3b4620202a14040420a4092d842a4828ae3aa49) (_W 0x768470a2901190145206b0930683f48ac092829e9)))))) (_J 40 (_J 40 (_W 142031977510) (_W 135495)) (_J 40 (_J 40 (_W 139750) (_W 144972968007)) (_J 40 (_J 40 (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x6fc702402a14800804241401243a1615241457a909ac) (_W 0x50fcb1463dca2545e8510ca05413c7534c3834e544f1c3fca0a494472963e))) (_J 38 (_J 38 (_J 29 (_J 29 (_W 0x1488e0aed212e12124) (_C 14 0 (_C 1 0 (_W 0x7683464476e4c09f490e) (_W 0xaf8e1a088878b134676be9ae)) (_C 1 0 (_W 0x5fc700585804348101602c1a0a887366010fca86f2151) (_W 0x15a21b121293101190fc24990fc05412a8969)))) (_C 1 0 (_W 0x2b400fc260e0d7) (_W 0xaf8e488878a6813487e9a9686b))) (_W 0xa68ca3b8c0fcc51502)) (_J 38 (_J 38 (_W 142099069990) (_W 143671)) (_J 38 (_J 38 (_C 1 0 (_W 0x76864576c4c09f4909686b) (_W 0x15a01b121293101190fc24990fc05412a8969)) (_W 135479)) (_J 38 (_J 38 (_C 14 0 (_C 1 0 (_W 37862916367) (_W 0xaf8e1a088878b134676be9ae)) (_C 1 0 (_W 37862916367) (_W 0x15a21b121293101190fc24990fc05412a8969))) (_W 0x7223b4a44f09f4909686b)) (_J 38 (_W 0x2142394844f104878949686b) (_C 1 0 (_W 0x2b41f84240e0d7) (_W 0x15a01b121293101190fc24990fc05412a8969)))))))) (_J 29 (_J 29 (_W 0x1488e0aed212e12124) (_C 1 0 (_W 0x768040542808084148125ae2085490515c6249) (_W 0x33e3802aa4408950522041eb14041a3d07e0c05934f4c51f1))) (_C 1 0 (_W 0x2b400fc260e0d7) (_W 0x33e3902aa4408950522041ea8302808347a11c5934f4c51f1)))) (_J 29 (_J 29 (_W 4398176) (_W 0x42a143401a024a00923ad2a4828ce44848)) (_C 18 0 (_W 0x354150a1a00d0125004904f2a4828ce44848) (_W 0x11220402a148424a009256b2a4828aed312249)))) (_J 40 (_J 40 (_C 1 0 (_W 37859778831) (_W 0x15a01b121293101190fc24990fc05412a8969)) (_W 7735144567)) (_J 40 (_J 38 (_J 38 (_J 38 (_W 143097889) (_W 0x1620147691480080424140124854044a920b33478851ac)) (_J 38 (_J 38 (_W 0x674742de5a162d11c0080b0160d0545b0194742ab2553873a4599151) (_W 0x620283f09289e2092b28ae521686b)) (_J 38 (_J 38 (_W 142099069990) (_W 143671)) (_J 38 (_J 38 (_W 0x2142384944f104878949686b) (_W 0x4286a8419c15c3426)) (_J 38 (_J 38 (_W 0x24423b4c44f13487e9a9686b) (_W 980310290551)) (_J 38 (_W 0x1225341fb44f134578de9a9686b) (_W 135479))))))) (_W 0x58471945fc742c5a148010162d0545b0192911645405a0d59e2b4599151)) (_C 1 0 (_J 29 (_J 29 (_W 4398176) (_W 0x19f1c854280200680928024833aa6a2a4828ce44848)) (_W 0x10e033e599a81409824e4850481a2a56a0390521a01433a60d0e8)) (_W 0x15a01b121293101190fc24990fc05412a8969)))))))))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_J 38 (_J 38 (_J 38 (_W 143097889) (_W 0x76804054280800480a0092d75042a4828ae629)) (_J 38 (_J 38 (_W 0x5fc7c2c021a0088b0160d054439b30087e543790a8010) (_W 0x3985090009a8280248278524043f4c0a4073)) (_J 38 (_J 38 (_W 142099069990) (_W 143671)) (_J 38 (_J 38 (_W 0x76864576c4c09f4909686b) (_W 0x42a14340025a0a00923ad2a4828ce44848)) (_J 38 (_J 38 (_W 37861867791) (_W 980310290551)) (_J 38 (_W 0x58471945fc742c5a008a90160d0545b0192911645405a0d59e2b4599151) (_W 0x119f2c446541603c1a008b40b0682a2acd9824b50b22a02c2b97151))))))) (_W 0x17f1c95416150d004458b41510e62c031a8a8343f6c20b1)) (_W 0x15a01b121095101190fc24990fc05412a8969))) (_C 1 0 (_W 0x119f2c0719a8140982465050481a2a56a0390521a01433a60d0e8) (_W 0x33e3902aa4408152520041ea8302808347a11c5934f4c51f1)))) (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37867102455) (_W 0x5fc7cd44289d16a014268a602a632683f8822804868a91)) (_W 981383770231)) (_W 142367448101)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_J 24 (_J 24 (_W 4357216) (_W 0x854290849401244db105490519c2249)) (_C 18 0 (_W 0xc5854290849401244dc5490519c2249) (_C 1 0 (_W 0x33e3a682a0150a42125004906cd3d05490517c095524030) (_W 0x111f2c4f82224528c1012174924387494f65d08e5d04885331))))))) (_W 1124359205)) (_J 42 (_J 42 (_J 40 (_J 40 (_J 40 (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x1da01402ca02000402120a0092d842a4828be2ac) (_W 0x45fcbad6396a0a238fa0b2386b1c3508f1c854a8e94291e387e842ca196))) (_J 38 (_J 38 (_C 1 0 (_W 0x5fc72962c00d11c0080b0160d05443a043f2a19c2999151) (_W 0x1daa44620014488441d10d690c3a0fc23b228488b1)) (_W 0x1480c19477181f8c451502)) (_J 38 (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0x1daa44620014488441d10d690c3a0fc23b228488b1)) (_W 981383770231)) (_W 17035511)) (_W 0x42a14822024a009226e2a4828ce1aa49)) (_W 143932747839)) (_J 38 (_J 38 (_C 1 0 (_J 30 (_J 30 (_J 30 (_W 37866053879) (_W 981383770231)) (_W 0xed60b6c4a490bf686b)) (_W 0x42a14822024a009226e2a4828ce1aa49)) (_W 0x1daa44620014488441d10d690c3a0fc23b228488b1)) (_W 0x428013284800300868280248279524145f6aaa49)) (_J 38 (_J 38 (_C 1 0 (_W 37860819215) (_W 0x1daa44620014488441d10d690c3a0fc23b228488b1)) (_W 980310290551)) (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0xdf8f6c8910060d4068590221f4631a86a7d08e8d32489471)) (_W 981383770231)) (_W 0x334c2da1ff489a2bc44f686b)) (_W 0x42a14822024a009226e2a4828ce1aa49)) (_C 1 0 (_W 0x33e380a054ca3a000c021a0a00920d9a8a920a2f812aa49) (_W 0x1daa44620014488441d10d690c3a0fc23b228488b1)))))))) (_C 1 0 (_W 0x3b4028059404022020a4092d842a4828be2aa49) (_W 0x5fc7ad44289d06a214268a602a632683f8822804868a91))) (_W 141280)) (_J 40 (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_C 1 0 (_W 0x33e38686a9d2504c227a0a028875020d5d4143a339605008) (_W 0x1dac4462048051221107442c25a430e847ec8c1600))) (_W 140515)) (_J 40 (_J 40 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x5fc72962c00d02c0088b0682a21cd98043f2a19c34a8010) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91))) (_C 18 0 (_C 1 0 (_W 0x1da150139650500280928024b706a4674d4848) (_W 0x24fe587f6639ca2ee39b31c650ef1c9539201c018c94ef1c47591e3111a52a39)) (_C 1 0 (_W 0x33e38260d0d53a4a627a0a028875020d5d4143a339605008) (_W 0x1da025888c4851221107442c25a430e847ec8c1600)))) (_C 14 0 (_W 0x128480c09487181f8c6902) (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x1da004028059404042120a0092d842a4828be2ac) (_W 0x89f97978830260640882f006114bac284a4507e2410a55233))) (_J 38 (_J 38 (_W 135479) (_W 0x1480c19477181f8c451502)) (_J 38 (_J 38 (_J 30 (_J 30 (_J 30 (_C 11 0 (_C 1 0 (_W 37868151031) (_W 0x15a050589084848288808c89e4c87e06c0a8b)) (_C 1 0 (_W 37868151031) (_W 0x5683f89084848288808c89e4c87e06c0908c929))) (_W 981383770231)) (_W 17035511)) (_W 0xa43f04f30c1dc03)) (_W 143932747839)) (_J 38 (_J 38 (_C 1 0 (_W 0xed11aa129244c225a477686b) (_W 0x1dac5206809280251706243f084c0a4073)) (_W 0xa4060420ee305f03f)) (_J 38 (_J 38 (_C 1 0 (_W 37861867791) (_W 0x1dac5206809280251706243f084c0a4073)) (_W 980310290551)) (_J 38 (_J 30 (_J 30 (_J 30 (_C 11 0 (_W 0x18e1756c89116a0342c8110fa244828b50d4fa11d1a64914) (_W 0x109487ed207e181181f8744093)) (_W 981383770231)) (_W 0x334c2da1ff489a2bc44f686b)) (_W 0xa43f04f30c1dc03)) (_C 11 0 (_C 1 0 (_W 0x33e3848160140a994740421a0a00920d9a8a920a2f812ac) (_W 0x89f9608b2f10604c0c8af006114bac284a4507e2410a55233)) (_C 1 0 (_W 0x5692426048481c2182f843f) (_W 0xed07e5206809280251706243f084c0a4073))))))))) (_C 11 0 (_W 0x168894b8909488908c90d364472b0b0b) (_C 1 0 (_W 0x3b4620280594040420a4092d842a4828be2aa49) (_W 0x7683f0a2901190145206b0930683f48ac092829e9)))))) (_J 40 (_J 40 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91)) (_W 981383770231)) (_W 17101047)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_C 18 0 (_W 0xc4854290849401244dc5490519c2249) (_C 1 0 (_W 0xcf8e5a02a148008049401241b35152414670d524030) (_W 0x111f2c3f82224528c1012174924387494f65d08e5d04885331))))) (_W 143899258943)) (_J 40 (_J 40 (_W 139750) (_W 135495)) (_J 40 (_J 40 (_J 38 (_J 38 (_J 38 (_W 143097889) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x89f9626a050884868c8e80a090344e9a506c0a4340288fa9) (_W 0x22fe5d6b1cb51fa190d6386a11e390a951d28523c70fd08594328a239))) (_C 1 0 (_W 0x5680430260e09703f) (_W 0x22fe5e6b1cb51fa190d6386a11e390a6842a3a50a478e23d94328a239)))) (_J 38 (_J 38 (_J 29 (_J 29 (_W 4398176) (_C 14 0 (_C 1 0 (_W 0x44fcb1d13502844243464850481a274d28360521a014478d1) (_W 0x22fe58cd6b1cb51fa2d6386a11e390a951d28523c70fd08594328b239)) (_C 1 0 (_W 0x5fc700452c5801a4080b0160d054439b30087e543386951) (_W 0x1da052231214488441d10d690c3a0fc23b228488b1)))) (_C 18 0 (_C 14 0 (_C 1 0 (_W 0x1bf1c34a704f70540a4d7) (_W 0x1bf1c54116b22445a8d90221f462c68350d4fa11d1a66471)) (_C 1 0 (_W 0x5690430260e09703f) (_W 0x24fe588f6639ca2ee39b31c650ef1c9539201c018c94ef1c47591e3111a52a39))) (_C 1 0 (_W 0xed068088e5c9a0095e4) (_W 0x1da025888c4851221107442c25a430e847ec8c1600)))) (_W 0x1480c19477181f8c451502)) (_J 38 (_J 38 (_J 29 (_J 29 (_W 4398176) (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91)) (_W 981383770231)) (_W 17035511)) (_W 0x854290849401244d11a5490519c2249))) (_C 1 0 (_W 0x2b4011c240e0d7) (_W 0x49fcbd6639ca2ee39b31c650ef1c9539201c018c94ef1c47591e3111a52a39))) (_W 143932747839)) (_J 38 (_J 38 (_C 1 0 (_J 30 (_J 30 (_J 30 (_W 37866053879) (_W 981383770231)) (_W 0xed60b6c4a490bf686b)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_W 0x40b42b86050c2bc03))) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91)) (_W 135479)) (_J 38 (_J 38 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 37860819215) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91))) (_C 18 0 (_C 1 0 (_W 0x5688430260e09703f) (_W 0x24fe587f6639ca2ee39b31c650ef1c9539201c018c94ef1c47591e3111a52a39)) (_C 1 0 (_W 0xed068088e5c9a0095e4) (_W 0x1da025888c4851221107442c25a430e847ec8c1600)))) (_W 980310290551)) (_J 38 (_J 30 (_J 30 (_J 30 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 37866053879) (_W 0x1bf1ed91222d4068590221f462c18350d4fa11d1a64d5471))) (_W 17133879)) (_W 981383770231)) (_W 0x8494843f89104a7686b)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_W 17133879))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x5688604240e09703f) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91))) (_C 18 0 (_C 1 0 (_W 0x5688430260e09703f) (_W 0x24fe587f6639ca2ee39b31c650ef1c9539201c018c94ef1c47591e3111a52a39)) (_C 1 0 (_W 0xed068088e5c9a0095e4) (_W 0x1da025888c4851221107442c25a430e847ec8c1600)))))))))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x7680500b2808084148125ae2085490517c4249) (_W 0x5fc7ad44289d06a214268a602a632683f8822804868a91))) (_C 1 0 (_W 0x5680430260e09703f) (_W 0x49fcbd6639ca2ee38b31ce50ef1c9539201c018c94ef1c47591e3111a52a39)))) (_J 29 (_J 29 (_W 4398176) (_W 0x10a004ca1200d012500491d69524145f6d4848)) (_C 18 0 (_W 0xd4850026509006809280248279524145f6d4848) (_C 1 0 (_W 0x33e38260d0d53a4a627a0a028875020d5d4143a339605008) (_W 0xbf8e1fc4843424c404654525a664472c090a6848))))) (_J 40 (_J 40 (_C 1 0 (_W 37858730255) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91)) (_W 7735144567)) (_J 40 (_J 38 (_J 38 (_J 38 (_W 143097889) (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0x22fe5d6b1cb50421f4321ac70d423c72152a3a50a478e23d94328a239)) (_W 981383770231)) (_W 0x21476914340008042414012443c4a808952416644fac)) (_J 29 (_J 29 (_W 4398176) (_W 0x8542908400a0092268ad2a4828ce429)) (_W 17068359)))) (_J 38 (_J 38 (_J 29 (_J 29 (_W 4398176) (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0x1bf1ed91220341a8d90221f462c18350d4fa11d1a64d5471)) (_W 981383770231)) (_W 0xad216050d0040080b0160d0545a8683304a028555233951)) (_W 0x1cc2908400a0092248ad0a4808ce449))) (_W 17068359)) (_W 0x9d509090a13c4131710fcb8482102a)) (_J 38 (_J 38 (_J 30 (_J 30 (_J 30 (_C 14 0 (_C 1 0 (_W 37867102455) (_W 0x22fe58cd6b1cb50421f45ac70d423c72152a3a50a478e23d94328b239)) (_C 1 0 (_W 37867102455) (_W 0xdf8e01ad91220341a8d90221f4631a86a7d08e8d32489471))) (_W 981383770231)) (_W 17035511)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_W 17068359))) (_W 143932747839)) (_J 38 (_J 38 (_J 30 (_J 30 (_J 30 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 37866053879) (_W 0x1bf1ed91220341a8d90221f462c18350d4fa11d1a64d5471))) (_W 17068359)) (_W 981383770231)) (_W 0x8484943f89104a7686b)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_W 17068359))) (_J 29 (_J 29 (_W 4398176) (_W 0x21453c745206808020500491d5b49524160107e44848)) (_W 17068359))) (_J 38 (_J 38 (_C 1 0 (_W 37860819215) (_W 0x49fcbb6639ca1241dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 980310290551)) (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37866053879) (_W 0x49fcbb6639ca2ee389216638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 981383770231)) (_W 0x334c2da1ff489a2bc44f686b)) (_J 29 (_J 29 (_W 4398176) (_W 0x854290849401244d11a5490519c2249)) (_W 17133879))) (_W 135479))))))) (_J 29 (_J 29 (_W 4398176) (_J 30 (_J 30 (_J 30 (_W 0x3644880d06a1644887d122414018350d4fa11d1a64d5471) (_W 981383770231)) (_W 0xb54e8a82802111d250144a8586435011ea0a1d1dc39051)) (_W 0x854290841481244d11a5490519c2249))) (_W 17068359))) (_C 1 0 (_J 29 (_J 29 (_W 4398176) (_W 0x67c70140a9947401a024a00920cea9a8a920a2f8154848)) (_W 0x4380cf962683930a02c1272428240d152b501c8290d00a17c9a8d0e8)) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91)))))))))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_J 38 (_J 38 (_J 38 (_W 143097889) (_W 0x7680500b280800480a0092d75042a4828be529)) (_J 38 (_J 38 (_W 0x5fc72962c00d0044580b0682a21cd98043f2a19c34a8010) (_W 0xed02a01856d89846b68be2686b)) (_J 38 (_J 38 (_W 0xed00a850000480a0092d71042a4828ee249) (_W 143932747839)) (_J 38 (_J 38 (_W 0x44fcb135028442464b4050481a274c98360521a0143bf50d1) (_W 0x10a004ca120012d0500491d69524145f6d4848)) (_J 38 (_J 38 (_W 37860819215) (_W 980310290551)) (_J 38 (_W 0x11df2c358f118030e8222d08c3a1a8bb39e0049a519350461dc49351) (_W 0x467cb1941298b01e0d0045a05834151566cc125a8591501617c4a951))))))) (_W 0x5fc70540498b088680222c5a0a887316018d4541a1fb5d68b1)) (_W 0x5fc7ad44281d26a014268a602a632683f8822804868a91))) (_C 1 0 (_W 0x467cb01c2683930a02c1232828240d152b501c8290d00a17c9a8d0e8) (_W 0x49fcbd6639ca0ee3ab31c650ef1c9539201c018c94ef1c47591e3111a52a39)))) (_W 140517)) (_J 42 (_J 42 (_C 1 0 (_W 37950353679) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91)) (_W 7701655671)) (_J 42 (_J 31 (_W 17100975) (_C 14 0 (_C 15 7 (_C 5 (-1) (_C 15 6 (_W 0x4290503aa115c284131710fca1f8502a) (_C 16 6 (_W 0x3d65534da2b8509a2bc477) (_J 40 (_J 40 (_J 40 (_W 17068359) (_W 141280)) (_J 40 (_J 40 (_W 0xa424643fc8ce30b087e08e2) (_W 140515)) (_J 40 (_J 40 (_W 17101127) (_W 17166663)) (_J 40 (_J 40 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37871296759) (_W 0x3b4da134a0202125004a2e0c488e982eb)) (_W 981383770231)) (_W 17101047)) (_W 0x800923cc309f)) (_W 17199431)) (_J 40 (_J 40 (_W 139750) (_C 0 3 (_W 18143670956103) (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37872345335) (_W 0x1da8d09a50100004940128b831223a43feb)) (_W 981383770231)) (_W 142535220261)) (_W 0x800923cc309f)))) (_J 40 (_J 40 (_C 1 0 (_J 30 (_J 30 (_J 30 (_W 37871296759) (_W 981383770231)) (_W 0x76a14476e4908490e7)) (_W 0x800923cc309f)) (_W 0x3b4da134a0202125004a2e0c488e982eb)) (_W 0x441487e10e309f)) (_J 40 (_J 40 (_C 1 0 (_W 37863973135) (_W 0x3b4da134a0202125004a2e0c488e982eb)) (_W 7735144567)) (_J 40 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37871296759) (_W 0xed3082d0a2909192141206b09306847ac0ce9)) (_W 981383770231)) (_W 0x255355a23847489a2bc477)) (_W 0x800923cc309f)) (_C 1 0 (_W 0x568050521f98384309f) (_W 0x3b4da134a0202125004a2e0c488e982eb)))))))))) (_J 29 (_J 29 (_W 0x149c92e14461610fcc922) (_C 1 0 (_W 0x2fe38081611c58b4012160d054439b30087e543790a8010) (_W 0xed3082d0a0909194141206b09306847ac0ce9))) (_W 17166679))))) (_J 29 (_J 29 (_W 0x149c92e14461610fcc922) (_C 1 0 (_W 0x477cb0d44a1ac788c1a3a488a30ea7620c758012694668c47b51) (_W 0xed01a0105a14121272428243f1246fac0ce9))) (_W 17101143))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x33e382e4165c0152244b8542511e73c0a8894339528070) (_W 0x1bf1cd6d901a0445a8d90221f462c88350d4fa11d1a66471))) (_W 17068375))) (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x1da0140280594842120a0092d21442a4828be2ac) (_W 0x45fcb0a23d6b1c2106a3f416470d6386a11e390a951d28523c711eca196))) (_J 38 (_J 38 (_C 1 0 (_W 0x5fc712452c58b48101602c1a0a88711043f2a19c2999151) (_W 0x49fcbd6638921945dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 0xa404472e03f181f8c411102)) (_J 38 (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37867102455) (_W 0x49fcbd6638921945dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 981383770231)) (_W 17035511)) (_W 0x6202a148424a009226e2a4828ce1aa49)) (_W 581130114560063)) (_J 38 (_J 38 (_C 1 0 (_J 30 (_J 30 (_J 30 (_W 37867102455) (_W 981383770231)) (_W 0x7685f6c4908490bf282b)) (_W 0x6202a148424a009226e2a4828ce1aa49)) (_W 0x49fcbd6638921945dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 0x4580500265210868280248521f9524145f6aaa49)) (_J 38 (_J 38 (_C 1 0 (_W 37861867791) (_W 0x49fcbd6638921945dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 980310290551)) (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37867102455) (_W 0xdf8e01ad91222d4068590221f4631a86a7d08e8d32489471)) (_W 981383770231)) (_W 0x3341fb7047489a2bc44f282b)) (_W 0x6202a148424a009226e2a4828ce1aa49)) (_C 1 0 (_W 0x33e382a0140a9948421a0a00920c7b1a8a920a2f812aa49) (_W 0x49fcbd6638921945dc736638ca1de392a81c018c94ef1c47591e3111a52a39)))))))) (_C 1 0 (_W 0x3b43202805948420a4092d21442a4828be2aa49) (_W 0x49fcbd6638921945dc716639ca1de392a81c018c94ef1c47591e3111a52a39))))) (_C 1 0 (_W 0x467cb1341c98500e093921412068a95a80e414868050be4c4598d0e8) (_W 0x5fc7ad44289d16a014268a602a632683f8822804868a91))))))) (_C 10 1 (_C 1 0 (_J 24 (_J 24 (_W 4357216) (_W 0x67c70d0140a9940824a00920d9a6a0a920a2f811eb4848)) (_W 0x467cb01c2683930a095921412068a95a80e22c0290d00a17c9a8d0e8)) (_W 0x5fc7cd40291d16a014268a602a632683f8822804868a91)) (_J 31 (_W 17100975) (_C 14 0 (_C 16 6 (_W 0x3d050d5343b8509a2bc477) (_C 0 3 (_J 40 (_J 40 (_J 40 (_W 17101127) (_W 141280)) (_J 40 (_J 40 (_W 0x102210a85010e012500492b595241457698c49) (_W 140515)) (_J 40 (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 0x42926f414f444f4140512b2e01498142fc4b605008)) (_W 143759)) (_W 0x2029487e521c607e07e902)) (_J 40 (_J 40 (_W 142132640806) (_W 17133895)) (_J 40 (_J 40 (_W 139750) (_W 18143402520647)) (_J 40 (_J 40 (_W 0x2145a0223945f10487894e) (_J 29 (_J 29 (_W 4398176) (_W 0x5a82a1405a024a00923ad2a4828ce44848)) (_W 143759))) (_J 40 (_J 40 (_W 0x2445a1a23c45f13487e9ae) (_W 7735144567)) (_J 40 (_W 0x2445ae6ab45f134578de9ae) (_C 1 0 (_J 29 (_J 29 (_W 4398176) (_W 0x19f1c8120a8501680928024833aa6a2a4828ce44848)) (_W 147855)) (_W 0xaf8e088b434878b13487e9ae)))))))))) (_C 1 0 (_J 29 (_J 29 (_W 4398176) (_W 0x7680404042a140428a0092d75042a4828ae649)) (_W 147855)) (_W 0xed049084d0a09394141206b002983423c504a6011))) (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37870248183) (_W 0x22fe5ac842ad6386a5f45ac70d423c72152a3a50a478e23d94328b239)) (_W 981383770231)) (_W 142468111397)) (_J 29 (_J 29 (_W 4398176) (_W 0x842a140824a0092268ad2a4828ce449)) (_W 143759))))) (_J 38 (_J 38 (_J 38 (_W 143097889) (_C 1 0 (_W 0x1da0144280594082120a0092d21442a4828be2ac) (_W 0x45fcb0a23842ad6386a5f416470d6386a11e390a951d28523c711eca196))) (_J 38 (_J 38 (_C 1 0 (_W 0x5fc712492c58350101602c1a0a88711043f2a19c2999151) (_W 0x49fcb3256cc71949dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 0xa404472e03f181f8c411102)) (_J 38 (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37868151031) (_W 0x49fcb3256cc71949dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 981383770231)) (_W 17035511)) (_W 0x6242a140824a009226e2a4828ce1aa49)) (_W 598722300604479)) (_J 38 (_J 38 (_C 1 0 (_W 0x227e583e335028256434050481a274629b0290d00a1dd290d1) (_W 0x49fcb3256cc71949dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 0x4588500265020868280248521f9524145f6aaa49)) (_J 38 (_J 38 (_C 1 0 (_W 37862916367) (_W 0x49fcb3256cc71949dc736638ca1de392a81c018c94ef1c47591e3111a52a39)) (_W 980310290551)) (_J 38 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37868151031) (_W 0xdf8e01b590224d4068590221f4631a86a7d08e8d32489471)) (_W 981383770231)) (_W 0x3341fb7047489a2bc44f282b)) (_W 0x6242a140824a009226e2a4828ce1aa49)) (_C 1 0 (_W 0x33e382a2140a9940821a0a00920c7b1a8a920a2f812aa49) (_W 0x49fcb3256cc71949dc736638ca1de392a81c018c94ef1c47591e3111a52a39)))))))) (_C 1 0 (_W 0x3b43242805940820a4092d21442a4828be2aa49) (_W 0x49fcb3256cc71949dc716639ca1de392a81c018c94ef1c47591e3111a52a39)))))))))))
private theorem cutR78x0x3 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x0x3F):False:=
 _goL 32 7 ctx cutR78x0x3F cutR78x0x3U 45 h (by decide +kernel)
theorem liteRate78x0 {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (width:g=8->8<=r->w<=r+4+i)
 (node:0<g->i<=e)
 (src:g=0->e=1->i+v=0) :
 let Cr:=e8Cr i v e g a
 let Mk:=e8Mk b k r w g a
 let Pu:=e8Pu i v k r e w g a
 let Ou:=e8Ou k r e g a
 let M3:=e8M3 b k r w g a
 0<=(8)*(i)+(-4)*(b)+(-7)*(v)+(3)*(k)+(2)*(r)+(-3)*(e)+(-2)*(w)+(-1)*(g)+(1)*(4*D)+(1)*(g-g%16)+(2)*(if 0<g then e else 0)+(3)*(Mk)+(2)*(Pu)+(1)*(Ou)+(3)*(M3):=by
 intro Cr Mk Pu Ou M3
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at cs gd zd ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·try simp only [if_neg (show ¬0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g):=by clear * - g0;omega
  have c21:(0<=(-1)*g):=by clear * - g0;omega
  have c22:(0<=(-1)*w+r+i):=by clear * - wi;omega
  have c23:((0<=w)\/(0<=w+k)):=by clear * - zero;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=r+-2)/\((0<=(-1)*w)/\((0<=w)\/(0<=-1+w+k))))):=by clear * - z3;omega
  have c25:((0<=k+(-1)*r+w+(4)*D)\/(0<=(-1)*k+r+(-1)*w+(4)*D)):=by clear * - zl;omega
  have c26:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c27:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c28:(0<=-1+(-8)*i+(4)*b+(7)*v+(-3)*k+(-2)*r+(3)*e+(2)*w+g+(-4)*D+(-16)*(g/16)+(-3)*Mk+(-2)*Pu+(-1)*Ou+(-3)*M3):=by clear * - bad;omega
  have c29:(0<=Mk):=by clear * - g0 Mk;unfold Mk e8Mk;split <;> omega
  have c30:(0<=(-1)*Mk):=by clear * - g0 Mk;unfold Mk e8Mk;split <;> omega
  have c31:(0<=Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c32:(0<=(-1)*Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c33:(0<=Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c34:(0<=(-1)*Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c35:(0<=M3):=by clear * - g0 M3;unfold M3 e8M3;split <;> omega
  have c36:(0<=(-1)*M3):=by clear * - g0 M3;unfold M3 e8M3;split <;> omega
  exact cutR78x0x0 [((r-e)/2),(g/16),(g/8),(z/8),D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=(-1)*g+r):=by clear * - far;omega
  have c26:((0<=(-2)*g+w+r)\/(0<=(-2)*g+i+r)):=by clear * - far;omega
  have c27:((0<=(-5)*g+(4)*r)\/(0<=(-2)*g+w+r)):=by clear * - far;omega
  have c28:((0<=(-1)*w+r+i)\/((0<=w+(-2)*g+(-1)*a+r)/\(0<=(-1)*w+(2)*g+a+(-1)*r))):=by clear * - far;omega
  have c29:(0<=(-1)*w+(2)*r+i):=by clear * - far;omega
  have c30:((((0<=-9+g)\/(0<=7+(-1)*g))\/(0<=7+(-1)*r))\/(0<=(-1)*w+r+4+i)):=by clear * - width;by_contra! neg;have hyp:=width (by omega) (by omega);omega
  have c31:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c32:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c33:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c34:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c35:(0<=-1+(-8)*i+(4)*b+(7)*v+(-3)*k+(-2)*r+e+(2)*w+g+(-4)*D+(-16)*(g/16)+(-3)*Mk+(-2)*Pu+(-1)*Ou+(-3)*M3):=by clear * - bad;omega
  have c36:(0<=Mk):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c37:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-14+w)\/(0<=12+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-5+a)\/(0<=3+(-1)*a)))))))\/(0<=Mk+-1)):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c38:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c39:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c40:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c41:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c42:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c43:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x0x1 [((r-e)/2),(g/16),(g/8),(u/2),(z/8),D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=k+(-1)*r+w):=by clear * - near;omega
  have c25:(0<=(-1)*k+r+(-1)*w):=by clear * - near;omega
  have c26:(0<=(-2)*(n/2)+D):=by clear * - near;omega
  have c27:(((0<=-2+v)\/(0<=(-1)*v))\/(0<=r+-2)):=by clear * - near;omega
  have c28:(0<=u):=by clear * - near;omega
  have c29:(0<=(-1)*u):=by clear * - near;omega
  have c30:(0<=-1+n):=by clear * - near;omega
  have c31:((0<=(-1)*a+(-2)*g+w+r+(4)*n)\/(0<=(-2)*g+r+i+(8)*n)):=by clear * - near;omega
  have c32:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c33:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c34:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c35:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c36:(0<=-1+(-8)*i+(4)*b+(7)*v+(-3)*k+(-2)*r+e+(2)*w+g+(-4)*D+(-16)*(g/16)+(-3)*Mk+(-2)*Pu+(-1)*Ou+(-3)*M3):=by clear * - bad;omega
  have c37:(0<=Mk):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c38:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-14+w)\/(0<=12+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-5+a)\/(0<=3+(-1)*a)))))))\/(0<=Mk+-1)):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c39:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c40:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c41:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c42:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c43:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c44:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x0x2 [((r-e)/2),(g/16),(g/8),(n/2),(z/8),D,M3,Mk,Ou,Pu,a,b,e,g,i,k,n,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=w+(-2)*g+(-1)*a+r):=by clear * - high;omega
  have c26:(0<=(-1)*w+(2)*g+a+(-1)*r):=by clear * - high;omega
  have c27:(0<=(-1)*w+(2)*r+i+(-4)*v):=by clear * - high;omega
  have c28:(0<=(-5)*w+(4)*g+(4)*r+(-2)*e+(5)*i+2):=by clear * - high;omega
  have c29:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - high;omega
  have c30:((((0<=-9+g)\/(0<=7+(-1)*g))\/(0<=7+(-1)*r))\/(0<=(-1)*w+r+4+i)):=by clear * - width;by_contra! neg;have hyp:=width (by omega) (by omega);omega
  have c31:((0<=(-1)*g)\/(0<=(-1)*i+e)):=by clear * - node;by_contra! neg;have hyp:=node (by omega);omega
  have c32:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c33:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c34:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c35:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c36:(0<=-1+(-8)*i+(4)*b+(7)*v+(-3)*k+(-2)*r+e+(2)*w+g+(-4)*D+(-16)*(g/16)+(-3)*Mk+(-2)*Pu+(-1)*Ou+(-3)*M3):=by clear * - bad;omega
  have c37:(0<=Mk):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c38:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-14+w)\/(0<=12+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-5+a)\/(0<=3+(-1)*a)))))))\/(0<=Mk+-1)):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c39:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c40:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c41:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c42:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c43:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c44:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x0x3 [((r-e)/2),(g/16),(g/8),(u/2),(z/8),D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44⟩
private def cutR78x1x0F:List Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v18),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v18)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v12)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v16) _v12) (_m 2 _v0))),(_p _v16),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v18) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v19))),(_p _v10),(_p _v20),(_p (_a _v13 (_m (-8) _v2))),(_p (_a (_m (-1) _v13) (_m 8 _v2))),(_p (_a _v20 (_m (-8) _v3))),(_p (_a (_m (-1) _v20) (_m 8 _v3))),(_p (_a (_a (_a (_a (_m 4 _v17) (_m (-1) _v20)) (_m (-1) _v15)) _v16) (_m (-1) _v19))),(_p (_a (_a (_a (_a (_m (-4) _v17) _v20) _v15) (_m (-1) _v16)) _v19)),(_p _v13),(_p (_m (-1) _v13)),(_p (_a (_a (_m (-1) _v19) _v16) _v14)),(_al (_p _v19) (_p (_a _v19 _v15))),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v16 (_n (-2)))) (_bo (_p (_m (-1) _v19)) (_al (_p _v19) (_p (_a (_a (_n (-1)) _v19) _v15)))))),(_al (_p (_a (_a (_a _v15 (_m (-1) _v16)) _v19) (_m 4 _v5))) (_p (_a (_a (_a (_m (-1) _v15) _v16) (_m (-1) _v19)) (_m 4 _v5)))),(_al (_al (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12)))) (_bo (_p (_a _v14 _v18)) (_p (_a (_m (-1) _v14) (_m (-1) _v18))))),(_p (_a _v13 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v1)) (_n 8))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-22) _v14)) (_m 4 _v11)) _v18) (_m (-4) _v15)) (_m (-4) _v16)) (_m 7 _v12)) (_m 3 _v19)) (_m 2 _v13)) (_m (-8) _v5)) (_m (-16) _v1)) (_m (-4) _v4)) (_m (-1) _v7)) (_m (-6) _v9)) (_m (-5) _v8)) (_m (-1) _v6))),(_p _v4),(_p (_m (-1) _v4)),(_p _v7),(_p (_m (-1) _v7)),(_p _v9),(_p (_m (-1) _v9)),(_p _v8),(_p (_m (-1) _v8)),(_p _v6),(_p (_m (-1) _v6))]
private def cutR78x1x0U:UProof:=(_J 25 (_C 1 (-1) (_W 4846317203623) (_C 0 (-1) (_W 1115652134) (_C 12 0 (_W 0xa51da292544e8a48d04bca261913c110d0fc58470) (_C 15 2 (_C 17 (-1) (_W 0xa58e8086d1492a2745246825e5e513426203e4d06d058470) (_E (_s _v17 (_m 2 _v3)) (-1) (_W 0xa58ec086d1492a2745246825e5e513126803e4d06d058470) (_C 19 0 (_W 0x9f03a41194368a49513a2923412f2f2626346a5458790) (_C 15 0 (_W 0xb90ac6a1344a458911290a05717113cc99102a541c012) (_C 17 0 (_W 0x15f1c2906dda292544e8a48d04bcbca3a8744895058790) (_E (_s _v17 (_m 2 _v3)) 0 (_W 0x15f1ca906dda292544e8a48d04bcbca3a2750895058790) (_W 0x6ea851081a2169890a40c2898048911213c112249))))))) (_J 26 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_W 136166) (_W 17297623))) (_W 0x4012103442d31214818534046f04624090)))))) (_J 23 (_C 1 (-1) (_W 4846317203623) (_C 17 (-1) (_W 0x15a1b4524a89d1491a09792d39599920526950583d0) (_E (_s _v17 (_m 2 _v3)) (-1) (_W 0x15a3b4524a89d1491a09792d39593980526950583d0) (_J 26 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_W 136166) (_W 0xed1492a2745246825250ca28c89e0320d0fc58470))) (_C 0 (-1) (_W 1116438566) (_C 12 0 (_W 0x3583442d31214810300909089e5210fc00) (_C 19 0 (_W 0x1a800d001d11a2169890a40c2c2626227e6a4130) (_C 15 0 (_W 9291053610300674) (_W 0x620421a2169890a40c282023bd6240f0))))))))) (_C 1 (-1) (_W 4846317203623) (_C 17 (-1) (_W 0x15a1b4524a89d1491a09792d395999203e695058470) (_E (_s _v17 (_m 2 _v3)) (-1) (_W 0x15a3b4524a89d1491a09792d395939803e695058470) (_J 26 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_W 136166) (_W 0xed1492a2745246825250ca28c89e0320d0fc58470))) (_C 0 (-1) (_W 1116438566) (_C 12 0 (_W 0x9749a2522c488948502a3e11293113ea621fb40b0) (_C 19 0 (_W 0x1a800d001d11a2169890a40c2c2626227e6a4130) (_C 15 0 (_W 9291053610300674) (_W 0x620421a2169890a40c282023bd6240f0)))))))))))
private theorem cutR78x1x0 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x1x0F):False:=
 _goL 32 7 ctx cutR78x1x0F cutR78x1x0U 40 h (by decide +kernel)
private def cutR78x1x1F:List Formula:=[(_p _v15),(_p (_a (_m (-1) _v12) _v15)),(_p _v12),(_p _v19),(_p (_a (_a (_m (-1) _v15) (_m (-1) _v19)) (_n 1))),(_p _v13),(_p (_a (_m (-1) _v13) (_n 1))),(_p (_a (_a _v17 (_m (-1) _v13)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v17) _v13) (_m 2 _v0))),(_p _v17),(_p (_a _v16 _v15)),(_p (_a (_a (_a (_a (_m (-4) _v19) (_m 3 _v15)) (_m (-1) _v12)) (_m 2 _v16)) (_m (-1) _v20))),(_p _v11),(_p _v21),(_p (_a _v14 (_m (-8) _v2))),(_p (_a (_m (-1) _v14) (_m 8 _v2))),(_p (_a _v21 (_m (-8) _v4))),(_p (_a (_m (-1) _v21) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v18) (_m (-1) _v21)) (_m (-1) _v16)) _v17) (_m (-1) _v20))),(_p (_a (_a (_a (_a (_m (-4) _v18) _v21) _v16) (_m (-1) _v17)) _v20)),(_p (_a (_a _v6 _v18) (_m (-2) _v3))),(_p (_a _v14 (_n (-4)))),(_p _v21),(_p (_m (-1) _v21)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v13 (_n (-1)))) (_p (_a (_m (-1) _v13) (_n 1))))),(_p (_a (_m (-1) _v14) _v17)),(_al (_p (_a (_a (_m (-2) _v14) _v20) _v17)) (_p (_a (_a (_m (-2) _v14) _v15) _v17))),(_al (_p (_a (_m (-5) _v14) (_m 4 _v17))) (_p (_a (_a (_m (-2) _v14) _v20) _v17))),(_al (_p (_a (_a (_m (-1) _v20) _v17) _v15)) (_bo (_p (_a (_a (_a _v20 (_m (-2) _v14)) (_m (-1) _v11)) _v17)) (_p (_a (_a (_a (_m (-1) _v20) (_m 2 _v14)) _v11) (_m (-1) _v17))))),(_p (_a (_a (_m (-1) _v20) (_m 2 _v17)) _v15)),(_al (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_p (_a (_n 7) (_m (-1) _v17)))) (_p (_a (_a (_a (_m (-1) _v20) _v17) (_n 4)) _v15))),(_p (_a _v14 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v14) (_m 16 _v1)) (_n 8))),(_p (_a _v18 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v18) (_m 2 _v3)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-22) _v15)) (_m 4 _v12)) _v19) (_m (-4) _v16)) (_m (-4) _v17)) (_m 6 _v13)) (_m 3 _v20)) (_m 2 _v14)) (_m (-8) _v6)) (_m (-16) _v1)) (_m (-4) _v5)) (_m (-1) _v8)) (_m (-6) _v10)) (_m (-5) _v9)) (_m (-1) _v7))),(_p _v5),(_al (_al (_p (_m (-1) _v14)) (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_p (_m (-1) _v11)) (_al (_al (_p (_a (_n (-1)) _v15)) (_p (_a (_n (-1)) (_m (-1) _v15)))) (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))))))) (_p (_a _v5 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-14)) _v20)) (_p (_a (_n 12) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-5)) _v11)) (_p (_a (_n 3) (_m (-1) _v11))))))))) (_p (_a _v8 (_n (-1))))),(_p _v10),(_al (_al (_al (_p (_a (_n (-1)) _v15)) (_p (_a (_n (-1)) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_al (_p (_a (_n (-13)) _v20)) (_p (_a (_n 11) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-4)) _v11)) (_p (_a (_n 2) (_m (-1) _v11))))))))))) (_p (_a _v10 (_n (-1))))),(_p _v9),(_al (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))))))) (_p (_a _v9 (_n (-1))))),(_p _v7),(_al (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-6)) _v17)) (_p (_a (_n 4) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-12)) _v20)) (_p (_a (_n 10) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-1)) _v11)) (_p (_a (_n (-1)) (_m (-1) _v11))))))))) (_p (_a _v7 (_n (-1)))))]
private def cutR78x1x1U:UProof:=(_J 28 (_J 27 (_J 26 (_C 1 (-1) (_W 4846585737391) (_C 2 0 (_W 7677563007) (_W 0x1571d249513a2923412168a5a4172d50659874928e4550))) (_C 1 (-1) (_W 4846585737391) (_W 0x23442d31214806684b12322386455484010))) (_C 1 (-1) (_W 4846585737391) (_C 2 0 (_W 7677563007) (_C 0 3 (_W 0x42325782b9426) (_C 13 0 (_W 0x7232c240885109c8081a2165061a11d2d2c48a41f0) (_C 16 3 (_W 0x4095d20b4c4852019244ecdaaac8a460520) (_C 19 0 (_C 18 0 (_W 0x2940205a848110a213901034430c346b2b82a64350) (_C 16 4 (_W 0x2ac385b1d642b8ee2548b51893a11134630acd94d0360fe29c53a91c152) (_C 18 1 (_W 0x29405887048110a213901034430c346b2b82a64350) (_W 0x15a41c120442884e4040d10b1603ca1a1919c2a64170)))) (_W 0x44965848110a21390103442ca0c3423a5a466241f0)))))))) (_C 1 (-1) (_W 4846719955119) (_C 2 0 (_W 7678611583) (_J 30 (_J 30 (_J 30 (_J 37 (_J 37 (_W 155895) (_J 37 (_J 37 (_W 138982) (_C 1 0 (_W 37867098359) (_W 0x11a816989044240330619911c21fd484070))) (_J 37 (_C 1 0 (_W 37867098359) (_W 0xad2085a624004806515b322386455484090)) (_J 37 (_J 37 (_W 0x10b4c480382403242018664470c8aa909) (_W 140512)) (_J 37 (_C 1 0 (_W 37867098359) (_W 0x23502d3120a8480660c33223864604070)) (_W 139747)))))) (_C 1 0 (_W 37867098359) (_W 0x23502d3120490660c3322386455484070))) (_W 981652205687)) (_W 31412921397367)) (_C 0 3 (_W 0x42325b82b9426) (_C 16 4 (_C 13 0 (_W 0x94044605a6242900c931322395958310050) (_C 16 3 (_W 0x204ee985a6242900c91a43fcda948ac8a460520) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17232175)) (_J 37 (_C 1 0 (_W 0x8cf9604814d9206292544e8a40301a090b45485f5a11c68d458790) (_W 0x2de3a02a169890a4032a2921fe43f48ac8a460520)) (_J 37 (_J 37 (_W 0x844605a6240141201926264472b282a0621) (_W 140512)) (_J 37 (_W 0x6204a048110a2108432020688581f8d07e0aba86c0190) (_W 139747)))))) (_W 0x6204a048110a21192103442c0fc683f055d4352110190)))) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x6e80b50902214427202228858c2c68d654142a64350) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 0x11a21816989034240829810ac8087e319494050)) (_J 37 (_W 0x2b52a42d3120a8480e41858012b21233c624110) (_J 37 (_J 37 (_W 0x11a21816989005048105302159010fc606a2929) (_W 140512)) (_J 37 (_W 17199303) (_W 139747)))))) (_C 1 0 (_W 0x11a0345302d312049104a70564043f184251494050) (_W 0x2b41f85a6240920ca010b322386455484070))))) (_C 19 0 (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17199303)) (_J 37 (_C 1 0 (_W 0x5bc70148124521698901424032721f8f233d6a4110) (_W 0xad6085a624004806515b322386455484090)) (_J 37 (_J 37 (_W 0x14c0b4c4803824032424264470b084aa909) (_W 140512)) (_J 37 (_W 17264943) (_W 139747)))))) (_C 3 0 (_W 0x3740245a848110a21192111442c0fc68d654142a64350) (_C 1 0 (_W 0x11a034d302d312049104a70564043f184251494050) (_W 0x2b42785a6240920ca010b322386455484070)))) (_C 1 0 (_W 0x11a15518169890a403242413f22385941604070) (_W 0x2b42a1f85a6242900ca010b3223864604070))))))))))
private theorem cutR78x1x1 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x1x1F):False:=
 _goL 32 7 ctx cutR78x1x1F cutR78x1x1U 46 h (by decide +kernel)
private def cutR78x1x2F:List Formula:=[(_p _v15),(_p (_a (_m (-1) _v12) _v15)),(_p _v12),(_p _v20),(_p (_a (_a (_m (-1) _v15) (_m (-1) _v20)) (_n 1))),(_p _v13),(_p (_a (_m (-1) _v13) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v13)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v18) _v13) (_m 2 _v0))),(_p _v18),(_p (_a _v16 _v15)),(_p (_a (_a (_a (_a (_m (-4) _v20) (_m 3 _v15)) (_m (-1) _v12)) (_m 2 _v16)) (_m (-1) _v21))),(_p _v11),(_p _v22),(_p (_a _v14 (_m (-8) _v2))),(_p (_a (_m (-1) _v14) (_m 8 _v2))),(_p (_a _v22 (_m (-8) _v4))),(_p (_a (_m (-1) _v22) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v19) (_m (-1) _v22)) (_m (-1) _v16)) _v18) (_m (-1) _v21))),(_p (_a (_a (_a (_a (_m (-4) _v19) _v22) _v16) (_m (-1) _v18)) _v21)),(_p (_a _v14 (_n (-4)))),(_p _v22),(_p (_m (-1) _v22)),(_al (_al (_p (_a (_n (-2)) _v20)) (_p (_m (-1) _v20))) (_bo (_p (_a _v13 (_n (-1)))) (_p (_a (_m (-1) _v13) (_n 1))))),(_p (_a (_a _v16 (_m (-1) _v18)) _v21)),(_p (_a (_a (_m (-1) _v16) _v18) (_m (-1) _v21))),(_p (_a (_m (-2) _v3) _v6)),(_al (_al (_p (_a (_n (-2)) _v20)) (_p (_m (-1) _v20))) (_p (_a _v18 (_n (-2))))),(_p _v19),(_p (_m (-1) _v19)),(_p (_a (_n (-1)) _v17)),(_al (_p (_a (_a (_a (_a (_m (-1) _v11) (_m (-2) _v14)) _v21) _v18) (_m 4 _v17))) (_p (_a (_a (_a (_m (-2) _v14) _v18) _v15) (_m 8 _v17)))),(_p (_a _v14 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v14) (_m 16 _v1)) (_n 8))),(_p (_a _v17 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v3)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-22) _v15)) (_m 4 _v12)) _v20) (_m (-4) _v16)) (_m (-4) _v18)) (_m 6 _v13)) (_m 3 _v21)) (_m 2 _v14)) (_m (-8) _v6)) (_m (-16) _v1)) (_m (-4) _v5)) (_m (-1) _v8)) (_m (-6) _v10)) (_m (-5) _v9)) (_m (-1) _v7))),(_p _v5),(_al (_al (_p (_m (-1) _v14)) (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_p (_m (-1) _v11)) (_al (_al (_p (_a (_n (-1)) _v15)) (_p (_a (_n (-1)) (_m (-1) _v15)))) (_al (_p (_a (_n (-1)) _v20)) (_p (_a (_n (-1)) (_m (-1) _v20)))))))) (_p (_a _v5 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-8)) _v18)) (_p (_a (_n 6) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-14)) _v21)) (_p (_a (_n 12) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-5)) _v11)) (_p (_a (_n 3) (_m (-1) _v11))))))))) (_p (_a _v8 (_n (-1))))),(_p _v10),(_al (_al (_al (_p (_a (_n (-1)) _v15)) (_p (_a (_n (-1)) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v20)) (_p (_a (_n (-1)) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-8)) _v18)) (_p (_a (_n 6) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_al (_p (_a (_n (-13)) _v21)) (_p (_a (_n 11) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-4)) _v11)) (_p (_a (_n 2) (_m (-1) _v11))))))))))) (_p (_a _v10 (_n (-1))))),(_p _v9),(_al (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))))))) (_p (_a _v9 (_n (-1))))),(_p _v7),(_al (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-6)) _v18)) (_p (_a (_n 4) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-12)) _v21)) (_p (_a (_n 10) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-1)) _v11)) (_p (_a (_n (-1)) (_m (-1) _v11))))))))) (_p (_a _v7 (_n (-1)))))]
private def cutR78x1x2U:UProof:=(_J 31 (_C 3 1 (_C 3 0 (_C 1 (-1) (_W 4846854238375) (_C 2 0 (_W 7681753215) (_W 0x27502d31214806484332022b948416450310050))) (_C 1 (-1) (_W 4846854238375) (_C 0 (-1) (_W 1118011430) (_W 0x1021340e9148b122252140a029961d048ce5196d01c938a4390)))) (_W 0xcd1492a274524682464a4862d00e19c2008c0475058430)) (_C 1 0 (_C 1 (-1) (_W 4846720020647) (_C 3 1 (_C 2 0 (_W 7681753215) (_C 3 0 (_W 0x2de38871e148b122252140a13c7252050e804571e558448f8b4290) (_C 0 (-1) (_W 1118535718) (_C 13 0 (_W 0x13a3b4f68a49513a2923412b3968030de03e0d0fc58470) (_C 5 0 (_C 16 0 (_W 0x18e35144269cd129162444a42815471d10e19cc99f3541c012) (_W 0x13e404369ed1492a2745246825672d0061bc6d04d058790)) (_W 0x2144a84d39a2522c4889515471d008df5604328f8b43d0)))))) (_W 0x3b4768a49513a2923412b3968030de03e0d475058470))) (_W 0x768a49513a2923412169a62d0061bc07c04750583f0)))
private theorem cutR78x1x2 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x1x2F):False:=
 _goL 32 7 ctx cutR78x1x2F cutR78x1x2U 47 h (by decide +kernel)
private def cutR78x1x3F:List Formula:=[(_p _v15),(_p (_a (_m (-1) _v12) _v15)),(_p _v12),(_p _v19),(_p (_a (_a (_m (-1) _v15) (_m (-1) _v19)) (_n 1))),(_p _v13),(_p (_a (_m (-1) _v13) (_n 1))),(_p (_a (_a _v17 (_m (-1) _v13)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v17) _v13) (_m 2 _v0))),(_p _v17),(_p (_a _v16 _v15)),(_p (_a (_a (_a (_a (_m (-4) _v19) (_m 3 _v15)) (_m (-1) _v12)) (_m 2 _v16)) (_m (-1) _v20))),(_p _v11),(_p _v21),(_p (_a _v14 (_m (-8) _v2))),(_p (_a (_m (-1) _v14) (_m 8 _v2))),(_p (_a _v21 (_m (-8) _v4))),(_p (_a (_m (-1) _v21) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v18) (_m (-1) _v21)) (_m (-1) _v16)) _v17) (_m (-1) _v20))),(_p (_a (_a (_a (_a (_m (-4) _v18) _v21) _v16) (_m (-1) _v17)) _v20)),(_p (_a (_a _v6 _v18) (_m (-2) _v3))),(_p (_a _v14 (_n (-4)))),(_p _v21),(_p (_m (-1) _v21)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v13 (_n (-1)))) (_p (_a (_m (-1) _v13) (_n 1))))),(_p (_a (_a (_a _v20 (_m (-2) _v14)) (_m (-1) _v11)) _v17)),(_p (_a (_a (_a (_m (-1) _v20) (_m 2 _v14)) _v11) (_m (-1) _v17))),(_p (_a (_a (_a (_m (-1) _v20) (_m 2 _v17)) _v15) (_m (-4) _v19))),(_p (_a (_a (_a (_a (_a (_m (-5) _v20) (_m 4 _v14)) (_m 4 _v17)) (_m (-2) _v13)) (_m 5 _v15)) (_n 2))),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v11 (_n (-1)))) (_p (_a (_m (-1) _v11) (_n 1))))),(_al (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_p (_a (_n 7) (_m (-1) _v17)))) (_p (_a (_a (_a (_m (-1) _v20) _v17) (_n 4)) _v15))),(_p (_a _v14 (_m (-16) _v1))),(_p (_a (_a (_m (-1) _v14) (_m 16 _v1)) (_n 8))),(_p (_a _v18 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v18) (_m 2 _v3)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-22) _v15)) (_m 4 _v12)) _v19) (_m (-4) _v16)) (_m (-4) _v17)) (_m 6 _v13)) (_m 3 _v20)) (_m 2 _v14)) (_m (-8) _v6)) (_m (-16) _v1)) (_m (-4) _v5)) (_m (-1) _v8)) (_m (-6) _v10)) (_m (-5) _v9)) (_m (-1) _v7))),(_p _v5),(_al (_al (_p (_m (-1) _v14)) (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_p (_m (-1) _v11)) (_al (_al (_p (_a (_n (-1)) _v15)) (_p (_a (_n (-1)) (_m (-1) _v15)))) (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))))))) (_p (_a _v5 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-14)) _v20)) (_p (_a (_n 12) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-5)) _v11)) (_p (_a (_n 3) (_m (-1) _v11))))))))) (_p (_a _v8 (_n (-1))))),(_p _v10),(_al (_al (_al (_p (_a (_n (-1)) _v15)) (_p (_a (_n (-1)) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_al (_p (_a (_n (-13)) _v20)) (_p (_a (_n 11) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-4)) _v11)) (_p (_a (_n 2) (_m (-1) _v11))))))))))) (_p (_a _v10 (_n (-1))))),(_p _v9),(_al (_al (_al (_p (_a (_n (-8)) _v16)) (_p (_a (_n 6) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))))))) (_p (_a _v9 (_n (-1))))),(_p _v7),(_al (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_al (_p (_a (_n (-7)) _v16)) (_p (_a (_n 5) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-6)) _v17)) (_p (_a (_n 4) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-12)) _v20)) (_p (_a (_n 10) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-9)) _v14)) (_p (_a (_n 7) (_m (-1) _v14)))) (_al (_p (_a (_n (-1)) _v11)) (_p (_a (_n (-1)) (_m (-1) _v11))))))))) (_p (_a _v7 (_n (-1)))))]
private def cutR78x1x3U:UProof:=(_C 1 (-1) (_W 4846585737391) (_C 2 0 (_W 7677563007) (_C 18 3 (_C 13 0 (_C 15 0 (_C 16 7 (_C 1 0 (_C 18 2 (_C 3 0 (_W 0x8d4893a4169890a400689833242ca02020a1f8310050) (_W 0x8d01a7127482d31214811833242ca02020a1f8310050)) (_C 0 2 (_W 0x3160291a27c20ae1232c4b) (_J 43 (_J 43 (_J 43 (_W 17035615) (_W 0x420a86d16e68ae9646b68be12d)) (_J 43 (_J 43 (_C 0 3 (_W 144503304263) (_J 30 (_J 30 (_J 30 (_W 37870244087) (_W 981517987959)) (_W 142568774693)) (_W 0xa48027cc309f))) (_W 142099119141)) (_J 43 (_J 43 (_W 151903) (_W 140773)) (_J 43 (_J 43 (_W 4845914648839) (_W 7701688439)) (_J 43 (_C 16 6 (_W 0x8513a425823b88262e21f96848502a) (_C 17 6 (_W 0x420c9034c23cc30806f) (_C 0 3 (_W 141835923527) (_J 30 (_J 30 (_J 30 (_W 37870244087) (_W 981517987959)) (_W 142635883557)) (_W 0xa48027cc309f))))) (_W 0x29090b400fc15c344305f090d)))))) (_C 11 1 (_W 0x518388e3681cf961fa41523a2923412168e9402321a4b40685fbe2bcc687b0) (_C 9 1 (_C 5 0 (_C 6 (-1) (_C 10 0 (_C 16 6 (_W 0x854093a4245788262e21f96848502a) (_W 0x37d0a9694d0631de43d29a392b432368814092cda27d0f85f5a11a38)) (_W 0x3ae3ba223ee589bf2d348f1a8598f1a8c78e1a808f966fc776ca88be8e847cb0fa387fd13e18702c458)) (_W 0x3b4848e5b94c87a534725686565b50910b087e2c1fd511e0b038)) (_W 0x668891bf1c1df9698a050ca5f44290505f1cfd326052246692f8e2688f9a0ea38)) (_W 0x36638a223ee589bf2d348f1a9eb8e5a8c78e1a808f966fc776ca88be8e847cb0fa387fd13e18702c458)))))) (_W 0x2de3802318169890a4032a353321fa4543f460520)) (_W 0x374668338ef25e8cd1c95a191b4730299b450a2104804f5611838)) (_C 0 2 (_W 0x31252344f8415c2465606b) (_W 0x8104215196120442884e4040d10e20d10c08035b591129))) (_C 18 2 (_C 3 0 (_C 15 0 (_C 0 3 (_W 0x2040a069cd0cf911cb82e2020a04d2d4902) (_C 16 3 (_W 0x40b5d20b4c4852019264ccda948ac8a460520) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17166639)) (_J 37 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0xb78e12049902d31202848064e508b7233d6a4110) (_W 0xcd31ac169890a4006906866486040416450310050))) (_W 17035503)) (_J 37 (_J 37 (_W 17264943) (_W 140512)) (_J 37 (_W 0x4088d609022144208864041d10e20d10c08035b45614210) (_W 139747)))))) (_W 0x4088d609022144232420e8871068860401ada2a88894210)))) (_W 0x10a034ce905a62429001a260cc90b2808082c8a0621)) (_C 17 6 (_W 0xef09a12e3a2b72d148b122252140a8ba3a1d15a6ac385a11c0ca112541c012) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17166639)) (_J 37 (_C 1 0 (_W 0x135f2c5b06f1f249513a2907c068249d0c2a7c8492d0120fc875058790) (_W 0xcd11a03542d312148186866486040416450310050)) (_J 37 (_J 37 (_W 0x5a1681d50902214421086405071068860401b02911129) (_W 140512)) (_J 37 (_W 0x5a1681d50902214420886405071068860401b02a14210) (_W 139747)))))) (_W 0x5a1681d50902214423242838834430200d81488894210)))) (_C 15 0 (_C 17 5 (_W 0x3d0d213344b89a2bc4b467) (_C 0 2 (_W 1107655718) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17166639)) (_J 37 (_C 1 0 (_W 0x9cf961c475b417a249513a2908c068242d1d280464349680d0bf7d4687b0) (_W 0x33572c2d31214806506866486040416450310050)) (_J 37 (_J 37 (_W 17232175) (_W 140512)) (_J 37 (_J 29 (_J 29 (_W 4398176) (_W 17035503)) (_C 1 0 (_W 0x14f1c058d50b4c4809824032631a0292b21233c624070) (_W 0x335b2c2d3120060900ca090b0cc90c092c8c0050))) (_W 139747)))))) (_J 41 (_J 41 (_J 41 (_W 17101135) (_W 141536)) (_J 41 (_J 41 (_J 29 (_J 29 (_W 4398176) (_W 17166575)) (_W 0x1cdc97a0de389a390b472368e5248b1490ada010fc5a4d41e0c438)) (_W 140771)) (_J 41 (_J 41 (_J 29 (_J 29 (_W 4398176) (_W 0x529848101601442324206885059068d654142a64350)) (_W 0x59c7792f42e84d1c85a391b472924299b450a21124d45611838)) (_W 0x84942401f948f181f8c6902)) (_J 41 (_J 41 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37872341239) (_W 0x33572c2d31204906506866486040416450310050)) (_W 981517987959)) (_W 17133815)) (_J 29 (_J 29 (_W 4398176) (_W 0x56a848110a211921034424580587286867142a64170)) (_W 0x375524a800e8a40d1485a2928c02c24492d0120fc875058430))) (_W 18349158363199)) (_J 41 (_J 41 (_W 140006) (_W 17035599)) (_J 41 (_J 41 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37872341239) (_W 0x33572c2d31204906506866486040416450310050)) (_W 981517987959)) (_W 0x9567145708be181207e902)) (_W 0x6eaa495001d1481a290b45252a048925a025820875058410)) (_W 0x1ba5b413124a82703a2903452168a60424692d01ac18954687b0)) (_J 41 (_J 41 (_C 19 0 (_C 1 0 (_W 4846585671943) (_W 0x335b2c2d31204906506866486040416450310050)) (_J 29 (_J 29 (_W 4398176) (_W 17592559)) (_W 0x16f1de6e4bd19a390b472368e5248b1490ada010fc5a4d41e0c438))) (_W 7735177335)) (_J 41 (_J 30 (_J 30 (_J 30 (_C 1 0 (_W 37872341239) (_W 0x33572c2d01112049065068664860496450310050)) (_W 981517987959)) (_W 0x2d213355a2bf489a2bc477)) (_W 0x2ee3dc97a0913472168e46d1c9ba4149525b41483f24d4560a838)) (_C 1 0 (_W 0x9cf961c475b417a249504607452068a42d1d280464349680d0bf7d4687b0) (_W 0x33572c2d31204906506866486040416450310050)))))))))) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 0x241e583a49e3d693e0a49a0a8b43d1724d158549e8150be14130a85b0) (_W 0x33572c2d11404906506866486040416450310050))) (_C 1 0 (_W 0x9cf96118388eb682f4492a07492068a42d1d280464349680d0bf7d4687b0) (_W 0x335b2c2d11404906504858664860496450310050))))))) (_J 45 (_J 45 (_J 45 (_W 144932897) (_C 1 0 (_W 0x53c702c06a2405a6242900c98b005a56424674aab) (_W 0x33403965002d3121480650686648604041645033))) (_J 45 (_J 45 (_W 0x5c9252160120442884e4040d10e20d1aca828510ac9) (_C 1 0 (_W 0x3b44e805c4674b00e2e23bc4013) (_W 0x12bf2ca66f089522d4624e8444d272a7c45340c7c22a352a91c152))) (_J 45 (_J 45 (_C 0 2 (_W 1132764198) (_J 39 (_J 39 (_J 39 (_W 143360033) (_C 1 0 (_W 0x907960e8278e13c7ad27c548150692a0d0f45c9d61527a0542f850496c) (_W 0x3344396585a62001480650686648604041645033))) (_J 39 (_J 39 (_W 0x5c9253090221405804e4040d10e20d1aca828510ac9) (_W 0x84a4027947f181f8c451502)) (_J 39 (_J 39 (_C 1 0 (_W 0x3345e965948b1220040a428141d188be7443026b0891f169) (_W 0x3344296585a6242900ca0d0cc90c08082c8a0621)) (_W 18280707256383)) (_J 39 (_J 39 (_C 1 0 (_W 0xa78e7b82d31090148064c581fe4470c4aa909) (_W 0x3344296585a6242900ca0d0cc90c08082c8a0621)) (_W 0x2a41c82d02c090221405804e4040d10e0e50d0ce20b20ac9)) (_J 39 (_J 39 (_C 1 0 (_W 37863973127) (_W 0x3344296585a6242900ca0d0cc90c08082c8a0621)) (_W 980310323319)) (_J 39 (_W 0x2b038cdc97a33404864ad0c8da396d42442b68043f168e4aa88f1) (_C 1 0 (_W 0xf78e1481301a1d816988a80a403246ad52564245f164249) (_W 0x3344296585a6242900ca0d0cc90c08082c8a0621)))))))) (_C 1 0 (_W 0x241e583a19413c7ad27c54835150687a2e4eb0a93d02a17c2824b5151) (_W 0x3344296585a6204900ca0d0cc90c08082c8a0621)))) (_W 0x11a2523c20ae1207e06b)) (_J 45 (_J 45 (_C 12 0 (_C 1 0 (_W 0x143f2c2d0621c3f8f0b864bd19a392b432368a58ec5805ad2da0b433916) (_W 0x334001cb2c2d3121480650686648604041645033)) (_C 0 2 (_W 0x1487e11e12e121206b) (_J 39 (_J 39 (_J 39 (_W 143360033) (_W 17199423)) (_J 39 (_J 39 (_W 0x5c9253090221405804e4040d10e20d1aca828510ac9) (_W 0x84052013ca3f8c0fc6228ab)) (_J 39 (_J 39 (_C 1 0 (_W 0x3349e965948b1220040a428141d188be7443026b0891f169) (_W 0x3348296585a6242900ca0d0cc90c08082c8a0621)) (_W 18349426733119)) (_J 39 (_J 39 (_C 1 0 (_W 0xa78ebb82d31090148064c581fe4470c4aa909) (_W 0x3348296585a6242900ca0d0cc90c08082c8a0621)) (_W 0x2a45c82d02c090221405804e4040d10e0e50d0ce20b20ac9)) (_J 39 (_J 39 (_C 1 0 (_W 37865021703) (_W 0x3348296585a6242900ca0d0cc90c08082c8a0621)) (_W 980310323319)) (_J 39 (_W 0x2b038cdc97a33404864ad0c8da396d42442b68043f168e4aa88f1) (_C 1 0 (_W 0xf78e1489301a1d816988a80a403246ad52564245f164249) (_W 0x3348296585a6242900ca0d0cc90c08082c8a0621)))))))) (_C 1 0 (_W 0x241e583a39413c7ad27c54835150687a2e4eb0a93d02a17c2824b5151) (_W 0x3348296585a6204900ca0d0cc90c08082c8a0621))))) (_W 0x4980d2771c8b00b4c485201926c94ac84c1639b12249)) (_J 45 (_J 45 (_C 1 0 (_W 37950484743) (_W 0x3340296585a6242900ca0d0cc90c08082c8a0621)) (_W 7668199543)) (_J 45 (_C 1 0 (_C 12 0 (_W 0x6681df96294717e3c12014728fd10a3340282f8e7e9930291233497c713433b16) (_C 5 0 (_C 6 (-1) (_C 9 0 (_C 10 0 (_C 17 5 (_W 0x1e88e13345a4389a2bc44f686b) (_C 0 2 (_W 1107704870) (_W 0x275883cb19413c7ad27c548b4950687a2e4eb0a93d02a17c2824b5151))) (_W 0x7ea1df961d4717e3c120147298519a01417c73f4c98148919a4be389a19d8a4d1)) (_W 0x7299df961d4717e3c12014fe88519a01417c73f4c98148919a4be389a19d8a4d1)) (_W 0x769ac0e3304864bd19a392b432b2da84885843f168e4aa88f1)) (_W 0x6689df961d4717e3c12014728fd10a41417c73f4c98148919a4be389a19d8a4d1))) (_W 0x334029650405a6242900ca0d0cc90c092c8a0621)) (_W 17854567))))))) (_C 11 0 (_C 1 0 (_W 0x14f1c040701a8269890a4032631a0292b21233c513149) (_W 0x3344296509a6242900ca0d0cc90c08082c8a0621)) (_C 1 0 (_C 12 0 (_W 0x6681df96048528e2fc7814b28fd10a3340282f8e7e9930291233497c713433b16) (_C 17 5 (_W 0x3d4d413344b89a2bc44f686b) (_W 0x214483cb39413c78d47c548b4950687a2e4eb0a93d02a19c68b5151))) (_W 0x334020296509a6242900ca0d0cc90c092c8a0621))))))) (_C 1 0 (_W 0x9df962fc7614728fd10a3340282f8e7e9930291233497c713584ab149a0ea38) (_C 18 5 (_C 13 0 (_W 0x188c89a8169890a40328343324302020a1f8310050) (_C 15 0 (_C 3 1 (_W 4496748823) (_C 6 (-1) (_J 29 (_J 29 (_W 4398176) (_C 5 1 (_C 16 10 (_W 0x2d2919114b447868449060043fc80a) (_C 17 11 (_W 0x420a90b447869880067) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17232175)) (_J 37 (_C 0 5 (_W 1107696678) (_C 2 2 (_W 0x2fe3852790b47a46a05a624150905155250d04b1a0fc5aa4110) (_W 0x27423e685a6242900c9306648594040416450310050))) (_J 37 (_J 37 (_W 17264943) (_W 140512)) (_J 37 (_W 17035503) (_W 139747)))))) (_W 0x5b4280d40b4c481241911c9925850024514940d0)))) (_W 0x299913502d312206506866486040416450310050))) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_W 17232175)) (_J 37 (_W 17035503) (_J 37 (_J 37 (_W 17264943) (_W 140512)) (_J 37 (_W 0xe46d4492a274522a80d0485a892d298b443027b0ea544f0) (_W 139747)))))) (_W 0x3913502d31204906504858664860496450310050))) (_W 0x397913502d3121481868706040416450310050))) (_W 0xcf1c8da892544e8a48d0485acd298b44302123b0e9551a9))) (_C 3 2 (_W 4429705495) (_C 0 5 (_W 0x75c717e385f1c5f8f028e51fa2146680565605292399a4be389ac923b6b1cba8f268610) (_J 37 (_J 37 (_W 17297583) (_J 37 (_J 37 (_W 138982) (_C 6 (-1) (_C 2 2 (_W 0xa4f9627c70a63827f2c89f970a8b18e5dc72540e8278e0ab2306b4f1d09f9613c7726387f0553c71b638) (_C 0 8 (_C 15 0 (_C 3 3 (_W 0x2340a0084d10ed5911cb82e2020a04d8902) (_W 0x768a911a11c2408851084619014182c4394b433862d308e4170)) (_W 0xb71c89e522c488941100a050744b1a430ea842221fbf189)) (_C 1 1 (_C 3 3 (_W 0x8d09a0542b948b12225190140a168c45f3a218135604cf8b43d0) (_W 0x24fe587ff2c298e67c711ca8b18e5dc72540e8278e0a9498ed1835a78e84fcb09e38bf0553c71b638)) (_C 0 12 (_W 0x210342f85a624150900ce092643f005105884050) (_C 2 4 (_W 0x16f1c2d04f1c5f693e2a45a028150687aa07ef50498131a6cc4086f0) (_C 0 13 (_W 0x524718e38de169890430480649048874cd3e21c029ba6b109) (_C 1 2 (_W 0x63c70b43bb49f1522d0140a8343d112607ef4238131a6cc4086f0) (_W 0x11a1fca45891128220140a0e88634861d07e1110fdf8c4370)))))))) (_W 0x4e98d429162444a0880502a0c6908ce1110fdf8c4370))) (_J 37 (_C 13 0 (_C 6 (-1) (_C 2 2 (_W 0x8f796168b88e1fc73b5124a89d14846034121f81190d2da034f483fbe2bcc687b0) (_C 0 8 (_C 15 0 (_C 3 3 (_W 0x2340a0084d1692f911cb82e2020a04d8902) (_W 0x768a911a08c23848110a2139014182c4394b433862d308e4170)) (_W 0xb71c92211ca458911290a050744b1a430ea842221fbf189)) (_C 1 1 (_W 0x33400902385a6240048064a69722385b5d484090) (_C 18 12 (_W 0x391b4ce847492a27452468242d6694c5a2181091d0fea8d44f0) (_C 2 4 (_W 0x48fcb17e38bf1db108e14728fd10a3340282f8f498148919a4be389a7f4848579a0ea38) (_C 0 13 (_W 0x524718e3d8611c2d3121480649048874cd3e21c029ba6b109) (_C 1 2 (_W 0x33400b02385a6240048064a69722385b5d484090) (_W 0x8d07e4423948b122252140a0e88634861d07e1110fdf8c4370)))))))) (_W 0x4e81131a8522c488948502a0c6908ce1110fdf8c4370)) (_C 2 2 (_W 0x23de585e0e238da0b436a249513a2908c068243f02321a4b4069e907f7d4687b0) (_C 6 (-1) (_C 5 1 (_C 0 8 (_C 15 0 (_C 9 1 (_C 10 1 (_C 18 7 (_W 0xe5140129a39cb82e2020a04d2d4902) (_C 3 3 (_W 4430065943) (_C 1 1 (_W 0x4efcb02fe5e5f1c570a3947e88519a014be99302912334afc713584ab149a0ea38) (_W 0xaf8f1a088cf8a134676be9ae)))) (_C 3 3 (_W 0x8d08d3a13c2d614800d1306648594040416450310050) (_W 0x8bf963e9598e57c715c28e530a3340290534e053b46695f8e26b6d3591cb38f268750))) (_C 3 3 (_W 0x8d06c3a13c71214800d1306648594040416450310050) (_W 0x8bf96328d98e57c715c29fd10a3340290534e053b46695f8e26b6d3591cb38f268750))) (_C 12 0 (_W 0x188867913ca458911290a050744b1a430ea842230893f3) (_C 3 3 (_W 0x8d10a6742785a62429001a260cc90b2808082c8a0621) (_W 0x768970522342b848110a2139014182c4394b433862c519611c9)))) (_C 1 1 (_W 0x26be586d1c9d1562de3e492a274520f80d04ac2a7c8495d0120fc76d458790) (_C 3 4 (_W 0x4684d0de169890a4006906866486040416450310050) (_C 0 10 (_W 0x3ae3817f2c5f8e97c715c28e51fa2146680565605292399a57e389ac923b6b1cba8f268610) (_C 16 22 (_W 0x1820e413c7134868823948b122252140a27948127a0058a0c9933541c012) (_C 2 4 (_W 0x8b7963214471b436a0f08e92544e8a41301a090fc04cb296865c907efd4687b0) (_C 3 5 (_W 0x8d03a23c2d31214800d1306648594040416450310050) (_C 15 0 (_C 17 27 (_C 9 1 (_C 16 26 (_W 0x2d51190359277844904090043fc80a) (_C 10 0 (_C 18 13 (_W 0x5242143493986100067) (_W 0x1bf1dac8e53851ca3f4428cd00a0be390a69c0a768cd25f1c4d6daa25268750)) (_C 18 13 (_W 0x2ce389a1745be4bd3c95a191b4730299b450a2104824d45611838) (_W 0x1bf1c7d2591ca70a394c28cd00a0be390a69c0a768cd25f1c4d6daa25268750)))) (_W 0x18e67447f5d91e96a1d1f47ada86a7d5291a0452296b1220c838)) (_C 1 2 (_W 0x4d7cb16c5bc70fce857492a274520f80d04ac2a7c8495d0120fc875058790) (_C 2 6 (_W 0x33423c72bfa638d91e96a1d1f55a86a7d48a1a0452296b1220c838) (_C 3 8 (_W 0x8d03a2dc2d31214800d1306648594040416450310050) (_C 1 3 (_W 0x277e5817f2c675f1c570a3947e88519a014be99302912334afc713584ab149a0ea38) (_W 0xcd18fd31c6c8f4b50e8fa316d4353e83f1a0452296b1220c838)))))) (_W 0x16e3923ca458911290a050744b1a430ea842230893f189))))))))) (_C 18 7 (_W 0x39092742785a62440c9306648594040416450310050) (_C 3 3 (_W 4429934871) (_C 1 1 (_W 0x4efcb02fe599a0be38ae14728fd10a414be99302912334afc713584ab149a0ea38) (_W 0xcd26a17fa638d91eae8fa316d4353e83f1a0452296b1220c838))))) (_C 18 7 (_W 0x39190742785a62429023070594040416450310050) (_C 3 3 (_W 4429902103) (_C 6 0 (_J 29 (_J 29 (_W 0x391b42be4bd19a392b432b29bc722c5242c39205a4d41e0c438) (_C 0 7 (_W 0x29a3a1a1914e389e169890a408844418a5a6171066ec6397b149) (_C 1 1 (_W 0x7bc70a486864f4470b4c482a120434855496917c5aa4110) (_W 0x19a9f42bf4c71b23d2d43aa2da868671a0452296b1220c838)))) (_W 17035503)) (_W 0x768e45fc97a334725686565b50910b0e1202d1c95511e0b038))))))) (_J 37 (_J 37 (_C 3 3 (_W 0x469ed4492a274522780d0487acd298b44302123b0e9551a9) (_W 0x8d08f92f4668e4310e168645d1cc1629215b4039205a4d26f1c8f1)) (_W 140512)) (_J 37 (_W 0x46a148b122250fc028141d10c690c3a0fc22308a44370) (_W 139747)))))) (_C 13 0 (_C 2 2 (_W 0x1df1c24150da07436a249513a29034539b0492d012694c605458470) (_C 3 3 (_W 0x4681d0888e1698902480689833242ca02020a1f8310050) (_C 1 1 (_W 0x5bc71344684729162444a02895013055c51d0887e50fdb8f4350) (_W 0x11a44423948b122250144a0e88634861d07e1110fdf8c4370)))) (_C 11 0 (_C 6 (-1) (_C 2 2 (_W 0x8f7961682305e0e2387f1ced4492a27452068a43f02321a5b4069e907f7d4687b0) (_C 5 1 (_C 9 0 (_C 10 0 (_C 0 8 (_C 15 0 (_C 18 7 (_W 0xe4140139a3dcb82e2020a04d2d4902) (_C 3 3 (_W 4430098711) (_C 1 1 (_W 0x277e5817f2c3f5f1c570a3947e88509a214be99302912334afc713584ab149a0ea38) (_W 0xaf8e9a088e78a134676be9ae)))) (_W 0x16e9917ca458911280a250744b1a430ea842230893f189)) (_C 1 1 (_W 0xc78e0aaa4248d60b4c481244055282b2021f8c0994940d0) (_C 18 11 (_W 0x13a17e390e14728fd10a1344282f8f5a8ca2f8e63220c8234d24be392e11038) (_C 2 4 (_W 0x91f962fc717e390e14728fd10a1344282f8f498148919a4be389a7f484ab149a0ea38) (_C 17 27 (_C 16 26 (_W 0x56802dc725ca458911280a250744b83a1d53621c0ca112541c012) (_C 18 13 (_W 0x5200103497986100067) (_W 0x1bf1cac8e4f851ca3f44284d10a0be390a69c0a768cd25f1c4d6daa25268750))) (_C 1 2 (_W 0x19a0d13c13c2d312049064a69722386455484090) (_W 0xcd14fd31c6c8f4351e8fa316d4353e83f1a0452296b1220c838))))))) (_C 3 3 (_W 0x8d08a3a17c2d604900d1306648594040416450310050) (_C 1 1 (_W 0x4efcb02fe58fa6be38ae147298509a214be99302912334afc713584ab149a0ea38) (_W 0xcd1b21dfa639f4351e8fa316d4353e83f1a0452296b1220c838)))) (_C 18 7 (_W 0x390d2742f8e240920c9306648594040416450310050) (_C 3 3 (_W 4430000407) (_C 1 1 (_W 0x4efcb02fe59ca4be38ae14fe88509a214be99302912334afc713584ab149a0ea38) (_W 0xcd28e1bfaec8f4351e8fa316d4353e83f1a0452296b1220c838))))) (_C 18 7 (_W 0x39090742f85a62440c9306648594040416450310050) (_C 3 3 (_W 4429967639) (_C 1 1 (_W 0x4efcb02fe599a2be38ae14728fd10a414be99302912334afc713584ab149a0ea38) (_W 0xcd26a19fa638d91eae8fa316d4353e83f1a0452296b1220c838)))))) (_C 18 7 (_W 0x13a0be3dbf1e051ca3f44284d10acd465a3220c8234d24be392e11038) (_C 3 3 (_W 4429902103) (_C 0 7 (_W 0x3ae39bf1c2f8f6fc7814728fd10a13442b2b029491ccd39ac923b6b1cba8f268610) (_C 1 1 (_W 0x9af961b473741681f05611d24a89d1481a295854f9093120fc76d458790) (_W 0x19a7f42bf4c71b23d0d47aa2da868671a0452296b1220c838)))))) (_C 6 (-1) (_C 2 2 (_W 0xa4f9627c74a63827f2c89f970a8b18e5dc725413c725591835a78e84fcb09e3b931c3f8207513c71b638) (_C 0 8 (_C 15 0 (_C 3 3 (_W 0x2340a0084d1293f911cb82e20244d2d4902) (_W 0x45fcb366395f1c6d09e14728fd10a1344290534e053b46695f8e26857591cb38f268750)) (_W 0x1641c9d11a13fa638d91e86a3d1f47ada86a7d52a22914b58911)) (_C 1 1 (_W 0x63c70b433b49f1522d0545a1e889303f7a11c098d00a4cc4086f0) (_C 2 4 (_W 0x33423c763427f4c71b23d0d47a3eab50d4fa916452296b1220c838) (_C 0 13 (_W 0xe48e089cb9bc27b49f1522d0545a1e8b5892de8f57b9012641cb30e998811) (_C 1 2 (_W 0x63c70b43fb49f1522d0545a1e889303f7a11c098d00a4cc4086f0) (_W 0xcd61a13fa638d91e86a3d1f462da86a7d08e452296b1220c838))))))) (_W 0x3f406a4d4e98e3647a1a8f545b50d0de452296b1220c838))))))))))))
private theorem cutR78x1x3 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x1x3F):False:=
 _goL 32 7 ctx cutR78x1x3F cutR78x1x3U 46 h (by decide +kernel)
theorem liteRate78x1 {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (width:g=8->8<=r->w<=r+4+i)
 (node:0<g->i<=e)
 (src:g=0->e=1->i+v=0) :
 let Cr:=e8Cr i v e g a
 let Mk:=e8Mk b k r w g a
 let Pu:=e8Pu i v k r e w g a
 let Ou:=e8Ou k r e g a
 let M3:=e8M3 b k r w g a
 0<=(22)*(i)+(-4)*(b)+(-1)*(v)+(4)*(k)+(4)*(r)+(-7)*(e)+(-3)*(w)+(-2)*(g)+(2)*(4*D)+(1)*(g-g%16)+(1)*(if 0<g then e else 0)+(4)*(Cr)+(1)*(Mk)+(6)*(Pu)+(5)*(Ou)+(1)*(M3):=by
 intro Cr Mk Pu Ou M3
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at cs gd zd ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·try simp only [if_neg (show ¬0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g):=by clear * - g0;omega
  have c21:(0<=(-1)*g):=by clear * - g0;omega
  have c22:(0<=(-1)*w+r+i):=by clear * - wi;omega
  have c23:((0<=w)\/(0<=w+k)):=by clear * - zero;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=r+-2)/\((0<=(-1)*w)/\((0<=w)\/(0<=-1+w+k))))):=by clear * - z3;omega
  have c25:((0<=k+(-1)*r+w+(4)*D)\/(0<=(-1)*k+r+(-1)*w+(4)*D)):=by clear * - zl;omega
  have c26:((((0<=-1+g)\/(0<=-1+(-1)*g))\/((0<=-2+e)\/(0<=(-1)*e)))\/((0<=i+v)/\(0<=(-1)*i+(-1)*v))):=by clear * - src;by_contra! neg;have hyp:=src (by omega) (by omega);omega
  have c27:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c28:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c29:(0<=-1+(-22)*i+(4)*b+v+(-4)*k+(-4)*r+(7)*e+(3)*w+(2)*g+(-8)*D+(-16)*(g/16)+(-4)*Cr+(-1)*Mk+(-6)*Pu+(-5)*Ou+(-1)*M3):=by clear * - bad;omega
  have c30:(0<=Cr):=by clear * - g0 Cr;unfold Cr e8Cr;split <;> omega
  have c31:(0<=(-1)*Cr):=by clear * - g0 Cr;unfold Cr e8Cr;split <;> omega
  have c32:(0<=Mk):=by clear * - g0 Mk;unfold Mk e8Mk;split <;> omega
  have c33:(0<=(-1)*Mk):=by clear * - g0 Mk;unfold Mk e8Mk;split <;> omega
  have c34:(0<=Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c35:(0<=(-1)*Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c36:(0<=Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c37:(0<=(-1)*Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c38:(0<=M3):=by clear * - g0 M3;unfold M3 e8M3;split <;> omega
  have c39:(0<=(-1)*M3):=by clear * - g0 M3;unfold M3 e8M3;split <;> omega
  exact cutR78x1x0 [((r-e)/2),(g/16),(g/8),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=(-1)*g+r):=by clear * - far;omega
  have c26:((0<=(-2)*g+w+r)\/(0<=(-2)*g+i+r)):=by clear * - far;omega
  have c27:((0<=(-5)*g+(4)*r)\/(0<=(-2)*g+w+r)):=by clear * - far;omega
  have c28:((0<=(-1)*w+r+i)\/((0<=w+(-2)*g+(-1)*a+r)/\(0<=(-1)*w+(2)*g+a+(-1)*r))):=by clear * - far;omega
  have c29:(0<=(-1)*w+(2)*r+i):=by clear * - far;omega
  have c30:((((0<=-9+g)\/(0<=7+(-1)*g))\/(0<=7+(-1)*r))\/(0<=(-1)*w+r+4+i)):=by clear * - width;by_contra! neg;have hyp:=width (by omega) (by omega);omega
  have c31:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c32:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c33:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c34:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c35:(0<=-1+(-22)*i+(4)*b+v+(-4)*k+(-4)*r+(6)*e+(3)*w+(2)*g+(-8)*D+(-16)*(g/16)+(-4)*Cr+(-1)*Mk+(-6)*Pu+(-5)*Ou+(-1)*M3):=by clear * - bad;omega
  have c36:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c37:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c38:(0<=Mk):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c39:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-14+w)\/(0<=12+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-5+a)\/(0<=3+(-1)*a)))))))\/(0<=Mk+-1)):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c40:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c41:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c42:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c43:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c44:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c45:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x1x1 [((r-e)/2),(g/16),(g/8),(u/2),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=k+(-1)*r+w):=by clear * - near;omega
  have c25:(0<=(-1)*k+r+(-1)*w):=by clear * - near;omega
  have c26:(0<=(-2)*(n/2)+D):=by clear * - near;omega
  have c27:(((0<=-2+v)\/(0<=(-1)*v))\/(0<=r+-2)):=by clear * - near;omega
  have c28:(0<=u):=by clear * - near;omega
  have c29:(0<=(-1)*u):=by clear * - near;omega
  have c30:(0<=-1+n):=by clear * - near;omega
  have c31:((0<=(-1)*a+(-2)*g+w+r+(4)*n)\/(0<=(-2)*g+r+i+(8)*n)):=by clear * - near;omega
  have c32:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c33:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c34:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c35:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c36:(0<=-1+(-22)*i+(4)*b+v+(-4)*k+(-4)*r+(6)*e+(3)*w+(2)*g+(-8)*D+(-16)*(g/16)+(-4)*Cr+(-1)*Mk+(-6)*Pu+(-5)*Ou+(-1)*M3):=by clear * - bad;omega
  have c37:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c38:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c39:(0<=Mk):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c40:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-14+w)\/(0<=12+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-5+a)\/(0<=3+(-1)*a)))))))\/(0<=Mk+-1)):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c41:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c42:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c43:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c44:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c45:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c46:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x1x2 [((r-e)/2),(g/16),(g/8),(n/2),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,n,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=w+(-2)*g+(-1)*a+r):=by clear * - high;omega
  have c26:(0<=(-1)*w+(2)*g+a+(-1)*r):=by clear * - high;omega
  have c27:(0<=(-1)*w+(2)*r+i+(-4)*v):=by clear * - high;omega
  have c28:(0<=(-5)*w+(4)*g+(4)*r+(-2)*e+(5)*i+2):=by clear * - high;omega
  have c29:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - high;omega
  have c30:((((0<=-9+g)\/(0<=7+(-1)*g))\/(0<=7+(-1)*r))\/(0<=(-1)*w+r+4+i)):=by clear * - width;by_contra! neg;have hyp:=width (by omega) (by omega);omega
  have c31:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c32:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c33:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c34:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c35:(0<=-1+(-22)*i+(4)*b+v+(-4)*k+(-4)*r+(6)*e+(3)*w+(2)*g+(-8)*D+(-16)*(g/16)+(-4)*Cr+(-1)*Mk+(-6)*Pu+(-5)*Ou+(-1)*M3):=by clear * - bad;omega
  have c36:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c37:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c38:(0<=Mk):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c39:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-14+w)\/(0<=12+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-5+a)\/(0<=3+(-1)*a)))))))\/(0<=Mk+-1)):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c40:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c41:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c42:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c43:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c44:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c45:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x1x3 [((r-e)/2),(g/16),(g/8),(u/2),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45⟩
private def cutR78x2x0F:List Formula:=[(_p _v13),(_p (_a (_m (-1) _v10) _v13)),(_p _v10),(_p _v17),(_p (_a (_a (_m (-1) _v13) (_m (-1) _v17)) (_n 1))),(_p _v11),(_p (_a (_m (-1) _v11) (_n 1))),(_p (_a (_a _v15 (_m (-1) _v11)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v15) _v11) (_m 2 _v0))),(_p _v15),(_p (_a _v14 _v13)),(_p (_a (_a (_a (_a (_m (-4) _v17) (_m 3 _v13)) (_m (-1) _v10)) (_m 2 _v14)) (_m (-1) _v18))),(_p _v9),(_p _v19),(_p (_a _v12 (_m (-8) _v3))),(_p (_a (_m (-1) _v12) (_m 8 _v3))),(_p (_a _v19 (_m (-8) _v4))),(_p (_a (_m (-1) _v19) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v16) (_m (-1) _v19)) (_m (-1) _v14)) _v15) (_m (-1) _v18))),(_p (_a (_a (_a (_a (_m (-4) _v16) _v19) _v14) (_m (-1) _v15)) _v18)),(_p _v12),(_p (_m (-1) _v12)),(_p (_a (_a (_m (-1) _v18) _v15) _v13)),(_al (_p _v18) (_p (_a _v18 _v14))),(_al (_al (_p (_a (_n (-2)) _v17)) (_p (_m (-1) _v17))) (_bo (_p (_a _v15 (_n (-2)))) (_bo (_p (_m (-1) _v18)) (_al (_p _v18) (_p (_a (_a (_n (-1)) _v18) _v14)))))),(_al (_p (_a (_a (_a _v14 (_m (-1) _v15)) _v18) (_m 4 _v6))) (_p (_a (_a (_a (_m (-1) _v14) _v15) (_m (-1) _v18)) (_m 4 _v6)))),(_p (_a _v12 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v12) (_m 16 _v2)) (_n 8))),(_p (_a _v9 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v9) (_m 2 _v1)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-7) _v13)) (_m 2 _v10)) (_m 5 _v17)) (_m (-2) _v14)) (_m (-1) _v15)) (_m 2 _v18)) (_m (-2) _v1)) (_m (-16) _v2)) (_m (-3) _v5)) _v8) (_m (-2) _v7))),(_p _v5),(_p (_m (-1) _v5)),(_p _v8),(_p (_m (-1) _v8)),(_p _v7),(_p (_m (-1) _v7))]
private def cutR78x2x0U:UProof:=(_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 37859778727) (_C 1 (-1) (_W 568127418471) (_W 0x840d1081141420ae09e008)))) (_C 2 (-1) (_W 37861875879) (_W 0x8d108408a00405f0184048)))
private theorem cutR78x2x0 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x2x0F):False:=
 _goL 32 7 ctx cutR78x2x0F cutR78x2x0U 37 h (by decide +kernel)
private def cutR78x2x1F:List Formula:=[(_p _v12),(_p (_a (_m (-1) _v9) _v12)),(_p _v9),(_p _v16),(_p (_a (_a (_m (-1) _v12) (_m (-1) _v16)) (_n 1))),(_p _v10),(_p (_a (_m (-1) _v10) (_n 1))),(_p (_a (_a _v14 (_m (-1) _v10)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v14) _v10) (_m 2 _v0))),(_p _v14),(_p (_a _v13 _v12)),(_p (_a (_a (_a (_a (_m (-4) _v16) (_m 3 _v12)) (_m (-1) _v9)) (_m 2 _v13)) (_m (-1) _v17))),(_p _v8),(_p _v18),(_p (_a _v11 (_m (-8) _v3))),(_p (_a (_m (-1) _v11) (_m 8 _v3))),(_p (_a _v18 (_m (-8) _v4))),(_p (_a (_m (-1) _v18) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v15) (_m (-1) _v18)) (_m (-1) _v13)) _v14) (_m (-1) _v17))),(_p (_a (_a (_a (_a (_m (-4) _v15) _v18) _v13) (_m (-1) _v14)) _v17)),(_p (_a _v11 (_n (-4)))),(_p _v18),(_p (_m (-1) _v18)),(_al (_al (_p (_a (_n (-2)) _v16)) (_p (_m (-1) _v16))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_p (_a (_m (-1) _v11) _v14)),(_al (_p (_a (_a (_m (-2) _v11) _v17) _v14)) (_p (_a (_a (_m (-2) _v11) _v12) _v14))),(_al (_p (_a (_m (-5) _v11) (_m 4 _v14))) (_p (_a (_a (_m (-2) _v11) _v17) _v14))),(_al (_p (_a (_a (_m (-1) _v17) _v14) _v12)) (_bo (_p (_a (_a (_a _v17 (_m (-2) _v11)) (_m (-1) _v8)) _v14)) (_p (_a (_a (_a (_m (-1) _v17) (_m 2 _v11)) _v8) (_m (-1) _v14))))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v14)) _v12)),(_p (_a _v11 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v11) (_m 16 _v2)) (_n 8))),(_p (_a _v8 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v8) (_m 2 _v1)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-7) _v12)) (_m 2 _v9)) (_m 5 _v16)) (_m (-2) _v13)) (_m (-1) _v14)) (_m 2 _v17)) (_m (-2) _v1)) (_m (-16) _v2)) (_m (-3) _v5)) _v7) (_m (-2) _v6))),(_p _v5),(_al (_al (_p (_m (-1) _v11)) (_al (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))) (_al (_p (_m (-1) _v8)) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))))))) (_p (_a _v5 (_n (-1))))),(_p (_a (_m (-1) _v7) (_n 1))),(_al (_p (_m (-1) _v7)) (_bo (_p _v12) (_p (_m (-1) _v12)))),(_al (_p (_m (-1) _v7)) (_bo (_p _v16) (_p (_m (-1) _v16)))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v13 (_n (-7)))) (_p (_a (_m (-1) _v13) (_n 7))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v14 (_n (-7)))) (_p (_a (_m (-1) _v14) (_n 7))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v17 (_n (-12)))) (_p (_a (_m (-1) _v17) (_n 12))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v11 (_n (-8)))) (_p (_a (_m (-1) _v11) (_n 8))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v8 (_n (-3)))) (_p (_a (_m (-1) _v8) (_n 3))))),(_p _v6),(_al (_al (_al (_p (_a (_n (-8)) _v13)) (_p (_a (_n 6) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-7)) _v14)) (_p (_a (_n 5) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_al (_p (_a (_n (-9)) _v11)) (_p (_a (_n 7) (_m (-1) _v11)))) (_al (_p (_a (_n (-2)) _v8)) (_p (_m (-1) _v8))))))) (_p (_a _v6 (_n (-1)))))]
private def cutR78x2x1U:UProof:=(_J 27 (_J 26 (_J 25 (_J 44 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4846988357799) (_C 3 0 (_W 7679656063) (_C 1 (-1) (_W 569201258599) (_W 0x211941009e50210c11c409e008))))) (_C 2 (-1) (_W 4847122575527) (_C 3 0 (_W 7680704639) (_C 1 (-1) (_W 569335476327) (_E (_s _v13 (_m 1 _v0)) 2 (_W 0x4232169e4244f0a094945608e94d6528a8) (_W 0x10808cb0804f2810823394216a08c8)))))) (_J 43 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4847122575527) (_W 0x11a41000472801060be09e008))) (_C 2 (-1) (_W 4847256793255) (_W 0x234c20008e500203f984028))) (_W 0x2100304a001103f984028))) (_J 44 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4846988357799) (_C 3 0 (_W 7679656063) (_C 1 (-1) (_W 569201258599) (_W 0x211941009e50210c11c409e008))))) (_C 2 (-1) (_W 4847122575527) (_C 3 0 (_W 7680704639) (_C 1 (-1) (_W 569335476327) (_E (_s _v13 (_m 1 _v0)) 2 (_W 0x4232169e4244f0a094945608e94d6528a8) (_W 0x10808cb0804f2810823394216a08c8)))))) (_J 43 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4847122575527) (_W 0x11a41000472801060be09e008))) (_C 2 (-1) (_W 4847256793255) (_W 0x234c20008e500203f984028))) (_W 0x2100304a001103f984028)))) (_J 44 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4846988357799) (_C 15 0 (_W 0x11a09e39020d13c58343694253121a2a1f9494030) (_C 3 0 (_W 7680704639) (_C 1 (-1) (_W 569335476327) (_W 0x211961009e50210c11c409e008)))))) (_C 2 (-1) (_W 4847122575527) (_C 3 0 (_W 7680704639) (_C 1 (-1) (_W 569335476327) (_C 15 1 (_W 0x11a03413c763432279d0caca2803f4b020920427c40f0) (_E (_s _v13 (_m 1 _v0)) 2 (_W 0x4272169e4244f0a094945608e94d6528a8) (_W 0x10908cb0804f2810823394216a08c8))))))) (_J 43 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4847122575527) (_W 0x11a41000472801060be09e008))) (_C 2 (-1) (_W 4847256793255) (_W 0x234c20008e500203f984028))) (_W 0x2100304a001103f984028)))) (_J 44 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4847122575527) (_C 15 0 (_W 0x11a09e3a020d13c5834361825312222a1f9494030) (_C 3 0 (_W 7681753215) (_C 1 (-1) (_W 569469694055) (_C 13 4 (_W 0x210103502013ca04504f0a087e540) (_C 1 0 (_W 0x21018121009e5000929434af0868) (_C 13 5 (_W 0x210143502013ca04504f0a087e540) (_C 1 1 (_W 0x2101c121009e5000929434af0868) (_C 13 6 (_W 0x210183502013ca04504f0a087e540) (_C 1 2 (_W 0x108088e121009e5000929434af0868) (_C 13 7 (_W 0x2101c3502013ca04504f0a087e540) (_C 1 3 (_W 0x10808ae121009e5000929434af0868) (_W 0xa447ca0c4144fe8280948614471144f28a8)))))))))))))) (_C 2 (-1) (_W 4847256793255) (_C 3 0 (_W 7681753215) (_C 1 (-1) (_W 569469694055) (_C 15 1 (_W 0xe4442d488289fd0545a50b4809487e108a8) (_J 35 (_J 35 (_W 17264807) (_J 35 (_J 35 (_W 138470) (_W 17166527)) (_J 35 (_W 0x1c80b49080474828116a42823bb504010) (_J 35 (_J 35 (_W 0xe5042011d20a0012844f11841) (_W 140000)) (_J 35 (_C 0 3 (_W 0x42b2678279426) (_C 2 0 (_W 0x11a09a10804f280043822f8c284048) (_W 0x8d608402794000fc233984048))) (_W 139235)))))) (_W 0xe5042011ca4012844f1184048))))))) (_J 43 (_J 23 (_J 23 (_W 4349024) (_C 2 (-1) (_W 4847256793255) (_C 3 0 (_W 7681753215) (_C 13 5 (_W 0x3917522120a23f414149508227d5543f0e02) (_W 0x8500242411ca00129434af0868))))) (_C 2 (-1) (_W 4847391010983) (_C 3 0 (_W 7682801791) (_C 0 3 (_W 0x42326b8279426) (_C 2 0 (_W 0x11a098109047280043822f8c284048) (_W 0x8d508482394000fc233984048)))))) (_J 42 (_J 23 (_J 23 (_W 4349024) (_C 13 5 (_W 0x7322122a0a1ff414149508233d43f0e02) (_W 0x848024280fca00129434af0868))) (_C 14 8 (_C 0 3 (_W 581762543647782) (_W 18145683697727)) (_W 0x848421407e500084b984048))) (_W 549823508679)))))
private theorem cutR78x2x1 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x2x1F):False:=
 _goL 32 7 ctx cutR78x2x1F cutR78x2x1U 47 h (by decide +kernel)
private def cutR78x2x2F:List Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v19),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v19)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v17 (_m (-1) _v12)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v17) _v12) (_m 2 _v0))),(_p _v17),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v19) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v20))),(_p _v10),(_p _v21),(_p (_a _v13 (_m (-8) _v3))),(_p (_a (_m (-1) _v13) (_m 8 _v3))),(_p (_a _v21 (_m (-8) _v5))),(_p (_a (_m (-1) _v21) (_m 8 _v5))),(_p (_a (_a (_a (_a (_m 4 _v18) (_m (-1) _v21)) (_m (-1) _v15)) _v17) (_m (-1) _v20))),(_p (_a (_a (_a (_a (_m (-4) _v18) _v21) _v15) (_m (-1) _v17)) _v20)),(_p (_a _v13 (_n (-4)))),(_p _v21),(_p (_m (-1) _v21)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_a _v15 (_m (-1) _v17)) _v20)),(_p (_a (_a (_m (-1) _v15) _v17) (_m (-1) _v20))),(_p (_a (_m (-2) _v4) _v7)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_p (_a _v17 (_n (-2))))),(_p _v18),(_p (_m (-1) _v18)),(_p (_a (_n (-1)) _v16)),(_al (_p (_a (_a (_a (_a (_m (-1) _v10) (_m (-2) _v13)) _v20) _v17) (_m 4 _v16))) (_p (_a (_a (_a (_m (-2) _v13) _v17) _v14) (_m 8 _v16)))),(_p (_a _v13 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v2)) (_n 8))),(_p (_a _v10 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v10) (_m 2 _v1)) (_n 1))),(_p (_a _v16 (_m (-2) _v4))),(_p (_a (_a (_m (-1) _v16) (_m 2 _v4)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-7) _v14)) (_m 2 _v11)) (_m 5 _v19)) (_m (-2) _v15)) (_m (-1) _v17)) (_m 2 _v20)) (_m (-2) _v1)) (_m (-16) _v2)) (_m (-3) _v6)) _v9) (_m (-2) _v8))),(_p _v6),(_al (_al (_p (_m (-1) _v13)) (_al (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))) (_al (_p (_m (-1) _v10)) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))))))) (_p (_a _v6 (_n (-1))))),(_p (_a (_m (-1) _v9) (_n 1))),(_al (_p (_m (-1) _v9)) (_bo (_p _v14) (_p (_m (-1) _v14)))),(_al (_p (_m (-1) _v9)) (_bo (_p _v19) (_p (_m (-1) _v19)))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v15 (_n (-7)))) (_p (_a (_m (-1) _v15) (_n 7))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v17 (_n (-7)))) (_p (_a (_m (-1) _v17) (_n 7))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v20 (_n (-12)))) (_p (_a (_m (-1) _v20) (_n 12))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v13 (_n (-8)))) (_p (_a (_m (-1) _v13) (_n 8))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v10 (_n (-3)))) (_p (_a (_m (-1) _v10) (_n 3))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-8)) _v15)) (_p (_a (_n 6) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))))))) (_p (_a _v8 (_n (-1)))))]
private def cutR78x2x2U:UProof:=(_J 49 (_C 2 (-1) (_W 4847256891559) (_J 31 (_C 4 1 (_C 3 0 (_W 7685947519) (_W 0x6e865010689e2c1a125a5a4a915ea622a1f9494030)) (_C 1 (-1) (_W 569469792359) (_W 0x1c9da390913c28246728ded0003f28e8))) (_C 4 0 (_C 3 0 (_W 7685947519) (_W 0x2f406944144fe828c92929284576928487e10888)) (_C 1 (-1) (_W 569469792359) (_W 0x1c9da390913c28246728ded0003f28e8))))) (_J 48 (_C 2 (-1) (_W 4847391109287) (_W 0x1da59090911c2825244f28ded0003f28e8)) (_W 0x721213924282524a43f28ded0003f28e8)))
private theorem cutR78x2x2 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x2x2F):False:=
 _goL 32 7 ctx cutR78x2x2F cutR78x2x2U 52 h (by decide +kernel)
private def cutR78x2x3F:List Formula:=[(_p _v12),(_p (_a (_m (-1) _v9) _v12)),(_p _v9),(_p _v16),(_p (_a (_a (_m (-1) _v12) (_m (-1) _v16)) (_n 1))),(_p _v10),(_p (_a (_m (-1) _v10) (_n 1))),(_p (_a (_a _v14 (_m (-1) _v10)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v14) _v10) (_m 2 _v0))),(_p _v14),(_p (_a _v13 _v12)),(_p (_a (_a (_a (_a (_m (-4) _v16) (_m 3 _v12)) (_m (-1) _v9)) (_m 2 _v13)) (_m (-1) _v17))),(_p _v8),(_p _v18),(_p (_a _v11 (_m (-8) _v3))),(_p (_a (_m (-1) _v11) (_m 8 _v3))),(_p (_a _v18 (_m (-8) _v4))),(_p (_a (_m (-1) _v18) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v15) (_m (-1) _v18)) (_m (-1) _v13)) _v14) (_m (-1) _v17))),(_p (_a (_a (_a (_a (_m (-4) _v15) _v18) _v13) (_m (-1) _v14)) _v17)),(_p (_a _v11 (_n (-4)))),(_p _v18),(_p (_m (-1) _v18)),(_al (_al (_p (_a (_n (-2)) _v16)) (_p (_m (-1) _v16))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_p (_a (_a (_a _v17 (_m (-2) _v11)) (_m (-1) _v8)) _v14)),(_p (_a (_a (_a (_m (-1) _v17) (_m 2 _v11)) _v8) (_m (-1) _v14))),(_p (_a (_a (_a (_m (-1) _v17) (_m 2 _v14)) _v12) (_m (-4) _v16))),(_p (_a (_a (_a (_a (_a (_m (-5) _v17) (_m 4 _v11)) (_m 4 _v14)) (_m (-2) _v10)) (_m 5 _v12)) (_n 2))),(_al (_al (_p (_a (_n (-2)) _v16)) (_p (_m (-1) _v16))) (_bo (_p (_a _v8 (_n (-1)))) (_p (_a (_m (-1) _v8) (_n 1))))),(_al (_p (_m (-1) _v11)) (_p (_a (_m (-1) _v12) _v10))),(_p (_a _v11 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v11) (_m 16 _v2)) (_n 8))),(_p (_a _v8 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v8) (_m 2 _v1)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-7) _v12)) (_m 2 _v9)) (_m 5 _v16)) (_m (-2) _v13)) (_m (-1) _v14)) (_m 2 _v17)) (_m (-2) _v1)) (_m (-16) _v2)) (_m (-3) _v5)) _v7) (_m (-2) _v6))),(_p _v5),(_al (_al (_p (_m (-1) _v11)) (_al (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))) (_al (_p (_m (-1) _v8)) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))))))) (_p (_a _v5 (_n (-1))))),(_p (_a (_m (-1) _v7) (_n 1))),(_al (_p (_m (-1) _v7)) (_bo (_p _v12) (_p (_m (-1) _v12)))),(_al (_p (_m (-1) _v7)) (_bo (_p _v16) (_p (_m (-1) _v16)))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v13 (_n (-7)))) (_p (_a (_m (-1) _v13) (_n 7))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v14 (_n (-7)))) (_p (_a (_m (-1) _v14) (_n 7))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v17 (_n (-12)))) (_p (_a (_m (-1) _v17) (_n 12))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v11 (_n (-8)))) (_p (_a (_m (-1) _v11) (_n 8))))),(_al (_p (_m (-1) _v7)) (_bo (_p (_a _v8 (_n (-3)))) (_p (_a (_m (-1) _v8) (_n 3))))),(_p _v6),(_al (_al (_al (_p (_a (_n (-8)) _v13)) (_p (_a (_n 6) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-7)) _v14)) (_p (_a (_n 5) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_al (_p (_a (_n (-9)) _v11)) (_p (_a (_n 7) (_m (-1) _v11)))) (_al (_p (_a (_n (-2)) _v8)) (_p (_m (-1) _v8))))))) (_p (_a _v6 (_n (-1)))))]
private def cutR78x2x3U:UProof:=(_J 45 (_C 2 (-1) (_W 4846988390567) (_C 15 0 (_W 0x8d04f1c810689e2c1a1a238c25312222a1f9494030) (_C 3 0 (_W 7681753215) (_C 1 (-1) (_W 569335509095) (_J 29 (_W 17068199) (_C 14 7 (_C 2 0 (_C 12 0 (_C 0 3 (_C 15 1 (_W 0xe494b4cd19e5a1710105007e902) (_C 10 0 (_C 13 6 (_C 15 2 (_W 0xe4b48102b9a33cb42e2020a04d8902) (_W 0x4e845a46d15e921201c5447f4b)) (_J 28 (_J 28 (_W 4389984) (_C 14 5 (_W 0x12c18d17e104f090474b) (_J 47 (_J 47 (_J 47 (_W 0x31b1e3d020041a278b068691247c02d27c2c08150) (_W 17133951)) (_J 47 (_J 47 (_W 18160179966023) (_W 17166719)) (_J 47 (_J 47 (_W 17101183) (_W 141797)) (_J 47 (_J 47 (_W 37933805823) (_W 7685042295)) (_J 47 (_W 0x1a9220d7349a4f89a27c6f447) (_W 0x94064d10b080804f281253504bf0868)))))) (_W 0x3100523c7a045a278b068691247c02d27c2c08150)))) (_J 47 (_J 47 (_J 47 (_J 23 (_J 23 (_W 4349024) (_C 15 3 (_W 0x10a11c2ea120227c40404342050b0a2fa4010) (_W 0x56964a53ccc8489e141292920a1a5272b22b896c9))) (_W 17887423)) (_W 17133951)) (_J 47 (_J 47 (_W 18160179966023) (_W 0x25734ba47843409a27c477)) (_J 47 (_J 47 (_W 17101183) (_W 141797)) (_J 47 (_J 47 (_W 37933805823) (_W 7685042295)) (_J 47 (_W 17166719) (_W 17395943)))))) (_J 23 (_J 23 (_W 4349024) (_C 14 5 (_W 0x19a39d91be3ac9489e14129240819068693213d2867c9) (_W 0x25000c9aa1209e5000a684b4af0868))) (_W 17887423))))) (_C 13 5 (_C 14 6 (_C 0 2 (_W 0x2455ae68b71344f896be9ae) (_W 141752332351)) (_J 36 (_J 36 (_W 17297575) (_J 36 (_J 36 (_W 138726) (_W 17461543)) (_J 36 (_W 0x420294b44390344209f) (_J 36 (_J 36 (_W 17363239) (_W 140256)) (_J 36 (_W 0x202949291e91bc407e08e2) (_W 139491)))))) (_W 0x1280e0c48088f121010d06f287e12048))) (_J 28 (_J 28 (_W 4389984) (_C 15 2 (_W 0x2142b83120227c40404280918b0a2fa4010) (_C 14 5 (_W 0x3d414d7345b89a27c4b467) (_J 36 (_J 36 (_W 17297575) (_J 36 (_J 36 (_W 138726) (_W 17461543)) (_J 36 (_W 0x3519ade390c080474828165352505048f0868) (_J 36 (_J 36 (_W 17363239) (_W 140256)) (_J 36 (_W 17035495) (_W 139491)))))) (_W 0x7e889314f2c8d4221d11d18f40549470a911122223c88010))))) (_J 36 (_J 36 (_W 17297575) (_J 36 (_J 36 (_W 138726) (_W 17461543)) (_J 36 (_W 17035495) (_J 36 (_J 36 (_W 17363239) (_W 140256)) (_J 36 (_C 1 0 (_C 13 8 (_C 15 2 (_W 0x390fca5a6686f487e565a17101208e2) (_W 0xa41820fe913c6209f)) (_W 0xa447280c48088e11101010c280bf48a8)) (_W 4430065927)) (_W 139491)))))) (_C 16 0 (_C 0 2 (_W 0x2459ae68af681344f8de9ae) (_W 0x310d00082b9ac1008e5200a6848f2d0868)) (_C 15 2 (_W 0x1c8287e5010f4c2011ca4420b0d0b680908ae0) (_W 0x2340883fad48088f121012141a8125248f4828)))))))) (_W 1116052517)) (_C 14 5 (_C 13 4 (_C 15 2 (_W 0x1c96c9a29cb0b42e2020a0854902) (_W 0x29000cf10c40ce24b)) (_C 9 0 (_W 0x2101050d411961009e5022045f0572b) (_C 13 5 (_C 15 2 (_W 0x5280183467946100067) (_W 0x14810738c40ee06b)) (_W 0x214505411961009e5022045f0572909)))) (_C 0 2 (_W 1107680294) (_W 0x149881ac1009e500084858378c2841)))) (_W 0x768246664244f0a09c00845f084d0b4888)) (_C 13 4 (_W 0x8400232c2013ca0410e2087e540) (_J 28 (_J 28 (_W 4389984) (_C 2 0 (_C 1 0 (_W 0x844d0082d0804f28004a53504bf0868) (_C 13 5 (_W 0x8405072c2013ca0410e2087e540) (_C 1 1 (_W 0x8404cd12d0804f28004a53504bf0868) (_C 13 6 (_W 0x8406072c2013ca0410e2087e540) (_W 0x31095341fc4144fe8280c50b0084f85c4010))))) (_W 0x37e3aea9f41a84f6b1c350093a6d1d011bdaa8136a09238))) (_J 23 (_J 23 (_W 4349024) (_C 2 0 (_W 0x33400105a1009e5000a684b4af0868) (_W 0x37e3bea9f41a84f6b1c350093a6d1d011bdaa8136a09238))) (_J 36 (_J 36 (_W 17297575) (_J 36 (_J 36 (_W 138726) (_W 17199295)) (_J 36 (_W 17035495) (_J 36 (_J 36 (_C 2 0 (_W 0x11a61a1008e905000868379841) (_W 0x1bf1e754fa0d423a48e1ac70d4024e9b47404810bed427b51)) (_W 140256)) (_J 36 (_C 15 1 (_W 0x46a010ba6041a23940b06a6a1952ea126a2794030) (_C 0 3 (_W 1124432934) (_C 2 0 (_W 0xb78e04864943f0804f280073526a02822fd53504010) (_W 0x46b2644144768e82808604037944f28a8)))) (_W 139491)))))) (_C 2 0 (_W 0x11a61a1008e520086837984048) (_W 0x6fc713fe83508ed6396a0d44e931068e8090217da84f6a09238)))))))))))) (_J 44 (_C 2 (-1) (_W 4847122608295) (_J 28 (_J 28 (_W 4389984) (_C 3 0 (_W 7681753215) (_C 13 5 (_W 0x28429c76640880308ebc0180310662a89e5c8ea84bf00a) (_C 15 2 (_W 0x2142b1200111e202024280918b0a2fa4010) (_J 29 (_W 17068199) (_C 2 0 (_C 0 3 (_J 36 (_J 36 (_W 17297575) (_J 36 (_J 36 (_W 138726) (_W 0x9139a8d11c2b3489a27c6f447)) (_J 36 (_W 17068327) (_J 36 (_J 36 (_W 0x3346322020a1f850e82829890816010bf89) (_W 140256)) (_J 36 (_W 17035495) (_W 139491)))))) (_W 0xa517aa740a80507ed44280510a4b42ab24090107f5425878030)) (_W 0x2241bc7196521208e5000e5352505045fa9ab0868)) (_W 0x66b110021d11d187474c57405033f6a5f40f0))))))) (_W 147823))) (_J 42 (_C 0 3 (_J 36 (_J 36 (_W 17035559) (_J 36 (_J 36 (_W 138726) (_W 0x2451a221fd4471347feb686b)) (_J 36 (_W 17068327) (_J 36 (_J 36 (_J 29 (_W 17264879) (_C 14 6 (_W 0xf6b44477691348f2e) (_W 0x1091059520a00128379841))) (_W 140256)) (_J 36 (_W 0x3180087ed13c20fe52524) (_W 139491)))))) (_W 0x12a7741680d14aaa6394a094529b454a4674a405928550)) (_C 13 5 (_W 0x1c84b8848692ee828292e067ab09090e02) (_J 28 (_J 28 (_W 4389984) (_W 0x108882808598a001135048f292b0868)) (_W 156015)))) (_J 36 (_J 36 (_W 17035559) (_J 36 (_J 36 (_W 138726) (_W 151847)) (_J 36 (_W 17068327) (_J 36 (_J 36 (_J 40 (_C 14 6 (_W 0xf6b44484771349f686b) (_W 0x1091068d20a00128379841)) (_W 0x95440504c5141f0e828292b08538b289)) (_W 140256)) (_J 36 (_J 40 (_J 28 (_J 28 (_W 4389984) (_W 17035495)) (_W 151919)) (_J 43 (_W 0x2981010506e828004c0ce5c122) (_W 9306048768558370))) (_W 139491)))))) (_J 40 (_W 0x7e83100a2045a9b58e5a83516a6d1d011bda84f6a09238) (_J 39 (_W 0x7e83100a2049a9358e5a83516a6d1d011bda84f6a09238) (_W 0x8b22a880a098a28e928292b085fc4010)))))))
private theorem cutR78x2x3 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x2x3F):False:=
 _goL 32 7 ctx cutR78x2x3F cutR78x2x3U 48 h (by decide +kernel)
theorem liteRate78x2 {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (width:g=8->8<=r->w<=r+4+i)
 (node:0<g->i<=e)
 (src:g=0->e=1->i+v=0) :
 let Cr:=e8Cr i v e g a
 let Mk:=e8Mk b k r w g a
 let Pu:=e8Pu i v k r e w g a
 let Ou:=e8Ou k r e g a
 let M3:=e8M3 b k r w g a
 0<=(7)*(i)+(-2)*(b)+(-5)*(v)+(2)*(k)+(1)*(r)+(-2)*(w)+(1)*(a-a%2)+(1)*(g-g%16)+(3)*(Cr)+(-1)*(Pu)+(2)*(Ou):=by
 intro Cr Mk Pu Ou M3
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at cs gd zd ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·try simp only [if_neg (show ¬0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g):=by clear * - g0;omega
  have c21:(0<=(-1)*g):=by clear * - g0;omega
  have c22:(0<=(-1)*w+r+i):=by clear * - wi;omega
  have c23:((0<=w)\/(0<=w+k)):=by clear * - zero;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=r+-2)/\((0<=(-1)*w)/\((0<=w)\/(0<=-1+w+k))))):=by clear * - z3;omega
  have c25:((0<=k+(-1)*r+w+(4)*D)\/(0<=(-1)*k+r+(-1)*w+(4)*D)):=by clear * - zl;omega
  have c26:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c27:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c28:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c29:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c30:(0<=-1+(-7)*i+(2)*b+(5)*v+(-2)*k+(-1)*r+(2)*w+(-2)*(a/2)+(-16)*(g/16)+(-3)*Cr+Pu+(-2)*Ou):=by clear * - bad;omega
  have c31:(0<=Cr):=by clear * - g0 Cr;unfold Cr e8Cr;split <;> omega
  have c32:(0<=(-1)*Cr):=by clear * - g0 Cr;unfold Cr e8Cr;split <;> omega
  have c33:(0<=Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c34:(0<=(-1)*Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c35:(0<=Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c36:(0<=(-1)*Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  exact cutR78x2x0 [((r-e)/2),(a/2),(g/16),(g/8),(z/8),Cr,D,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=(-1)*g+r):=by clear * - far;omega
  have c25:((0<=(-2)*g+w+r)\/(0<=(-2)*g+i+r)):=by clear * - far;omega
  have c26:((0<=(-5)*g+(4)*r)\/(0<=(-2)*g+w+r)):=by clear * - far;omega
  have c27:((0<=(-1)*w+r+i)\/((0<=w+(-2)*g+(-1)*a+r)/\(0<=(-1)*w+(2)*g+a+(-1)*r))):=by clear * - far;omega
  have c28:(0<=(-1)*w+(2)*r+i):=by clear * - far;omega
  have c29:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c30:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c31:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c32:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c33:(0<=-1+(-7)*i+(2)*b+(5)*v+(-2)*k+(-1)*r+(2)*w+(-2)*(a/2)+(-16)*(g/16)+(-3)*Cr+Pu+(-2)*Ou):=by clear * - bad;omega
  have c34:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c35:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c36:(0<=(-1)*Pu+1):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c37:((0<=(-1)*Pu)\/((0<=i)/\(0<=(-1)*i))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c38:((0<=(-1)*Pu)\/((0<=v)/\(0<=(-1)*v))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c39:((0<=(-1)*Pu)\/((0<=k+-7)/\(0<=(-1)*k+7))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c40:((0<=(-1)*Pu)\/((0<=r+-7)/\(0<=(-1)*r+7))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c41:((0<=(-1)*Pu)\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c42:((0<=(-1)*Pu)\/((0<=w+-12)/\(0<=(-1)*w+12))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c43:((0<=(-1)*Pu)\/((0<=g+-8)/\(0<=(-1)*g+8))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c44:((0<=(-1)*Pu)\/((0<=a+-3)/\(0<=(-1)*a+3))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c45:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c46:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  exact cutR78x2x1 [((r-e)/2),(a/2),(g/16),(g/8),(z/8),Cr,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=k+(-1)*r+w):=by clear * - near;omega
  have c25:(0<=(-1)*k+r+(-1)*w):=by clear * - near;omega
  have c26:(0<=(-2)*(n/2)+D):=by clear * - near;omega
  have c27:(((0<=-2+v)\/(0<=(-1)*v))\/(0<=r+-2)):=by clear * - near;omega
  have c28:(0<=u):=by clear * - near;omega
  have c29:(0<=(-1)*u):=by clear * - near;omega
  have c30:(0<=-1+n):=by clear * - near;omega
  have c31:((0<=(-1)*a+(-2)*g+w+r+(4)*n)\/(0<=(-2)*g+r+i+(8)*n)):=by clear * - near;omega
  have c32:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c33:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c34:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c35:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c36:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c37:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c38:(0<=-1+(-7)*i+(2)*b+(5)*v+(-2)*k+(-1)*r+(2)*w+(-2)*(a/2)+(-16)*(g/16)+(-3)*Cr+Pu+(-2)*Ou):=by clear * - bad;omega
  have c39:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c40:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c41:(0<=(-1)*Pu+1):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c42:((0<=(-1)*Pu)\/((0<=i)/\(0<=(-1)*i))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c43:((0<=(-1)*Pu)\/((0<=v)/\(0<=(-1)*v))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c44:((0<=(-1)*Pu)\/((0<=k+-7)/\(0<=(-1)*k+7))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c45:((0<=(-1)*Pu)\/((0<=r+-7)/\(0<=(-1)*r+7))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c46:((0<=(-1)*Pu)\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c47:((0<=(-1)*Pu)\/((0<=w+-12)/\(0<=(-1)*w+12))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c48:((0<=(-1)*Pu)\/((0<=g+-8)/\(0<=(-1)*g+8))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c49:((0<=(-1)*Pu)\/((0<=a+-3)/\(0<=(-1)*a+3))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c50:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c51:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  exact cutR78x2x2 [((r-e)/2),(a/2),(g/16),(g/8),(n/2),(z/8),Cr,D,Ou,Pu,a,b,e,g,i,k,n,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=w+(-2)*g+(-1)*a+r):=by clear * - high;omega
  have c25:(0<=(-1)*w+(2)*g+a+(-1)*r):=by clear * - high;omega
  have c26:(0<=(-1)*w+(2)*r+i+(-4)*v):=by clear * - high;omega
  have c27:(0<=(-5)*w+(4)*g+(4)*r+(-2)*e+(5)*i+2):=by clear * - high;omega
  have c28:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - high;omega
  have c29:((0<=(-1)*g)\/(0<=(-1)*i+e)):=by clear * - node;by_contra! neg;have hyp:=node (by omega);omega
  have c30:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c31:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c32:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c33:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c34:(0<=-1+(-7)*i+(2)*b+(5)*v+(-2)*k+(-1)*r+(2)*w+(-2)*(a/2)+(-16)*(g/16)+(-3)*Cr+Pu+(-2)*Ou):=by clear * - bad;omega
  have c35:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c36:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c37:(0<=(-1)*Pu+1):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c38:((0<=(-1)*Pu)\/((0<=i)/\(0<=(-1)*i))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c39:((0<=(-1)*Pu)\/((0<=v)/\(0<=(-1)*v))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c40:((0<=(-1)*Pu)\/((0<=k+-7)/\(0<=(-1)*k+7))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c41:((0<=(-1)*Pu)\/((0<=r+-7)/\(0<=(-1)*r+7))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c42:((0<=(-1)*Pu)\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c43:((0<=(-1)*Pu)\/((0<=w+-12)/\(0<=(-1)*w+12))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c44:((0<=(-1)*Pu)\/((0<=g+-8)/\(0<=(-1)*g+8))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c45:((0<=(-1)*Pu)\/((0<=a+-3)/\(0<=(-1)*a+3))):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c46:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c47:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  exact cutR78x2x3 [((r-e)/2),(a/2),(g/16),(g/8),(z/8),Cr,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47⟩
private def cutR78x3x0F:List Formula:=[(_p _v15),(_p (_a (_m (-1) _v12) _v15)),(_p _v12),(_p _v19),(_p (_a (_a (_m (-1) _v15) (_m (-1) _v19)) (_n 1))),(_p _v13),(_p (_a (_m (-1) _v13) (_n 1))),(_p (_a (_a _v17 (_m (-1) _v13)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v17) _v13) (_m 2 _v0))),(_p _v17),(_p (_a _v16 _v15)),(_p (_a (_a (_a (_a (_m (-4) _v19) (_m 3 _v15)) (_m (-1) _v12)) (_m 2 _v16)) (_m (-1) _v20))),(_p _v11),(_p _v21),(_p (_a _v14 (_m (-8) _v3))),(_p (_a (_m (-1) _v14) (_m 8 _v3))),(_p (_a _v21 (_m (-8) _v4))),(_p (_a (_m (-1) _v21) (_m 8 _v4))),(_p (_a (_a (_a (_a (_m 4 _v18) (_m (-1) _v21)) (_m (-1) _v16)) _v17) (_m (-1) _v20))),(_p (_a (_a (_a (_a (_m (-4) _v18) _v21) _v16) (_m (-1) _v17)) _v20)),(_p _v14),(_p (_m (-1) _v14)),(_p (_a (_a (_m (-1) _v20) _v17) _v15)),(_al (_p _v20) (_p (_a _v20 _v16))),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v17 (_n (-2)))) (_bo (_p (_m (-1) _v20)) (_al (_p _v20) (_p (_a (_a (_n (-1)) _v20) _v16)))))),(_al (_p (_a (_a (_a _v16 (_m (-1) _v17)) _v20) (_m 4 _v6))) (_p (_a (_a (_a (_m (-1) _v16) _v17) (_m (-1) _v20)) (_m 4 _v6)))),(_p (_a _v14 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v14) (_m 16 _v2)) (_n 8))),(_p (_a _v11 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v11) (_m 2 _v1)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-26) _v15)) (_m 3 _v12)) (_m 16 _v19)) (_m (-7) _v16)) (_m (-6) _v17)) (_m (-4) _v13)) (_m 8 _v20)) _v14) (_m (-4) _v1)) (_m (-4) _v6)) (_m (-80) _v2)) (_m (-8) _v5)) (_m 2 _v8)) (_m (-2) _v10)) (_m (-15) _v9)) (_m (-2) _v7))),(_p _v5),(_p (_m (-1) _v5)),(_p _v8),(_p (_m (-1) _v8)),(_p _v10),(_p (_m (-1) _v10)),(_p _v9),(_p (_m (-1) _v9)),(_p _v7),(_p (_m (-1) _v7))]
private def cutR78x3x0U:UProof:=(_J 25 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 37863973031) (_C 16 0 (_C 1 (-1) (_W 568798507111) (_W 0xa404278e42458840564104d009e9216941e8)) (_W 0x4213c72122c4202b200160c9a8047080d4b0050)))) (_C 2 (-1) (_W 37866070183) (_W 0x29e39890916210159000b0550238416a425970))) (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 37863973031) (_C 20 0 (_C 1 (-1) (_W 568798507111) (_W 0x5253c72122c4202b20822804f490b4a0830)) (_W 0x84278e42458840564002c4d008e109a941e8)))) (_C 2 (-1) (_W 37866070183) (_W 0x53c7252122c4202b2001606a047084d4a0890))))
private theorem cutR78x3x0 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x3x0F):False:=
 _goL 32 7 ctx cutR78x3x0F cutR78x3x0U 41 h (by decide +kernel)
private def cutR78x3x1F:List Formula:=[(_p _v16),(_p (_a (_m (-1) _v13) _v16)),(_p _v13),(_p _v20),(_p (_a (_a (_m (-1) _v16) (_m (-1) _v20)) (_n 1))),(_p _v14),(_p (_a (_m (-1) _v14) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v14)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v18) _v14) (_m 2 _v0))),(_p _v18),(_p (_a _v17 _v16)),(_p (_a (_a (_a (_a (_m (-4) _v20) (_m 3 _v16)) (_m (-1) _v13)) (_m 2 _v17)) (_m (-1) _v21))),(_p _v12),(_p _v22),(_p (_a _v15 (_m (-8) _v3))),(_p (_a (_m (-1) _v15) (_m 8 _v3))),(_p (_a _v22 (_m (-8) _v5))),(_p (_a (_m (-1) _v22) (_m 8 _v5))),(_p (_a (_a (_a (_a (_m 4 _v19) (_m (-1) _v22)) (_m (-1) _v17)) _v18) (_m (-1) _v21))),(_p (_a (_a (_a (_a (_m (-4) _v19) _v22) _v17) (_m (-1) _v18)) _v21)),(_p (_a (_a _v7 _v19) (_m (-2) _v4))),(_p (_a _v15 (_n (-4)))),(_p _v22),(_p (_m (-1) _v22)),(_al (_al (_p (_a (_n (-2)) _v20)) (_p (_m (-1) _v20))) (_bo (_p (_a _v14 (_n (-1)))) (_p (_a (_m (-1) _v14) (_n 1))))),(_p (_a (_m (-1) _v15) _v18)),(_al (_p (_a (_a (_m (-2) _v15) _v21) _v18)) (_p (_a (_a (_m (-2) _v15) _v16) _v18))),(_al (_p (_a (_m (-5) _v15) (_m 4 _v18))) (_p (_a (_a (_m (-2) _v15) _v21) _v18))),(_al (_p (_a (_a (_m (-1) _v21) _v18) _v16)) (_bo (_p (_a (_a (_a _v21 (_m (-2) _v15)) (_m (-1) _v12)) _v18)) (_p (_a (_a (_a (_m (-1) _v21) (_m 2 _v15)) _v12) (_m (-1) _v18))))),(_p (_a (_a (_m (-1) _v21) (_m 2 _v18)) _v16)),(_al (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_p (_a (_n 7) (_m (-1) _v18)))) (_p (_a (_a (_a (_m (-1) _v21) _v18) (_n 4)) _v16))),(_p (_a _v15 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v15) (_m 16 _v2)) (_n 8))),(_p (_a _v19 (_m (-2) _v4))),(_p (_a (_a (_m (-1) _v19) (_m 2 _v4)) (_n 1))),(_p (_a _v12 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v12) (_m 2 _v1)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-26) _v16)) (_m 3 _v13)) (_m 16 _v20)) (_m (-7) _v17)) (_m (-6) _v18)) (_m (-3) _v14)) (_m 8 _v21)) _v15) (_m (-4) _v1)) (_m (-4) _v7)) (_m (-80) _v2)) (_m (-8) _v6)) (_m 2 _v9)) (_m (-2) _v11)) (_m (-15) _v10)) (_m (-2) _v8))),(_p _v6),(_al (_al (_p (_m (-1) _v15)) (_al (_al (_p (_a (_n (-2)) _v14)) (_p (_m (-1) _v14))) (_al (_p (_m (-1) _v12)) (_al (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))) (_al (_p (_a (_n (-1)) _v20)) (_p (_a (_n (-1)) (_m (-1) _v20)))))))) (_p (_a _v6 (_n (-1))))),(_p (_a (_m (-1) _v9) (_n 1))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v13 (_n (-1)))) (_p (_a (_m (-1) _v13) (_n 1))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v17 (_n (-6)))) (_p (_a (_m (-1) _v17) (_n 6))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v18 (_n (-7)))) (_p (_a (_m (-1) _v18) (_n 7))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v21 (_n (-13)))) (_p (_a (_m (-1) _v21) (_n 13))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v15 (_n (-8)))) (_p (_a (_m (-1) _v15) (_n 8))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v12 (_n (-4)))) (_p (_a (_m (-1) _v12) (_n 4))))),(_p _v11),(_al (_al (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-1)) _v20)) (_p (_a (_n (-1)) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-8)) _v18)) (_p (_a (_n 6) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-2)) _v14)) (_p (_m (-1) _v14))) (_al (_al (_p (_a (_n (-13)) _v21)) (_p (_a (_n 11) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-4)) _v12)) (_p (_a (_n 2) (_m (-1) _v12))))))))))) (_p (_a _v11 (_n (-1))))),(_p _v10),(_al (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))))))) (_p (_a _v10 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-6)) _v18)) (_p (_a (_n 4) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-12)) _v21)) (_p (_a (_n 10) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12))))))))) (_p (_a _v8 (_n (-1)))))]
private def cutR78x3x1U:UProof:=(_J 28 (_J 27 (_J 26 (_J 46 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847525261487) (_C 3 0 (_W 7684903039) (_W 0x11772d0d1771c8d01a0ff68640d15a2f4da8150d35ab2c4682553a492ae38)))) (_C 2 (-1) (_W 4847659479215) (_C 3 0 (_W 7685951615) (_W 0x11772d8d1771c8d01a0ff68640d15a2f4da8151d35ab2c4682561a292ce38)))) (_J 45 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847659479215) (_W 0x49fcb4345dc72340680d6da1903456ab502a1a550b423a553a492ae38))) (_C 2 (-1) (_W 4847793696943) (_W 0x49fcb6345dc72340680d6da1903456ab502a3a550b423a561a292ce38))) (_W 0x8d1771c8d01a12d068ed0c81a2b45e9b502e5a11d2a9d01a292ce38))) (_J 46 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847525261487) (_W 0x33e39495229090fc680424e6f494a524643f48ad8a0930))) (_C 2 (-1) (_W 4847659479215) (_W 0x33e3a495229090fc680424e6f494c524643f48ae4909b0))) (_J 45 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847659479215) (_W 0x67c7492a45212138680424e6f494a5246447ad8a0930))) (_C 2 (-1) (_W 4847793696943) (_W 0x67c7692a45212138680424e6f494c5246447ae4909b0))) (_W 0xa4a9148481289234021272409f496e447ad884909b0)))) (_J 46 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847525261487) (_C 3 0 (_W 7684903039) (_C 1 (-1) (_W 569469825127) (_W 0x2342bc75939472321fad04a1a254cb815658d53242542904bf0))))) (_C 2 (-1) (_W 4847659479215) (_C 3 0 (_W 7685951615) (_C 1 (-1) (_W 569604042855) (_W 0x2342bc77939472321fad04a1a254cb8150531aa6484b6484cf0))))) (_J 45 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847659479215) (_W 0x113f2d64e51c8c8ce5a09192354b81565040d08e2542904bf0))) (_C 2 (-1) (_W 4847793696943) (_W 0x113f2de4e51c8c8ce5a09192354b815052081a11c4b6484cf0))) (_W 0x3939472320ca64ad048c91a254cb8170d08e254286484cf0)))) (_J 46 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847659479215) (_C 3 0 (_W 7685951615) (_C 1 (-1) (_W 569604042855) (_C 12 0 (_W 0xf4642b8e7a52548a4243f1a01592058b825e6832ad8a0ab0) (_C 19 1 (_W 0x2a638e82a025e5b0229439020041fbd06a2a27cfa1f9512e6e40b8a55162b4038c90) (_C 4 0 (_W 4429967639) (_C 12 2 (_W 0x870c83a434458848b108087f9000b6e4a0342a922b022395941b0) (_C 16 0 (_C 9 (-3) (_C 17 5 (_W 0x2d31014a1a35c83205043fc80a) (_C 7 (-1) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37883875575) (_W 0x15f1d24474949522911c680424e4a535c425e447ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0x9d10aba63442424588447c8005b4874081a154942b02239594010)) (_C 19 2 (_W 0x528240900920d10848b1088f9000b687e356ac22a1f95941b0) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37884924151) (_W 0x15f1ce4a4474949522911c680425a535c42467ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0x294124386884848b1088f9000b690e810342aeb02239594010))))) (_C 6 0 (_C 17 5 (_W 0x2d51014a1a35c83205043fc80a) (_C 7 (-1) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37884924151) (_W 0x15f1c6749495229090fc680424e4a535c425e447ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0x9d5ba634424245884043fc8005b4874081a154942b02239594010)) (_C 7 0 (_C 19 2 (_W 0x528a409320d10848b108087f9000b687e356ac22a1f95941b0) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37887021303) (_W 0x15f1d645f49495229090fc680425a535c42467ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0x14a2913c6884848b108087f9000b690e810342aeb02239594010))) (_C 12 3 (_W 0x18849a88e34724245884043fc8005b70901a13c22395941b0) (_C 1 1 (_W 4430197031) (_C 19 2 (_W 0x2940252448471a21091621010ff2003687e356ac22a1f95941b0) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37889118455) (_W 0x15f1de46749495229090fc680425a535c42467ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0xa500948ae3442122c42021fe4006d22546855d604472b28e8)))))))) (_C 7 (-1) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37883875575) (_W 0x15f1c8d09e9292a45212238424e4a535c425e447ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0x9d0cbba6344242458840447005b4874081a154942b02239594010)) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37883875575) (_W 0x15f1c640d09e9292a45212238425a535c42467ad8a0a10)) (_W 982591729783)) (_W 31442986168439)) (_W 0x390341fab8e5252548a42447084b022d80c1227832ad8a0a10))))) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37880729847) (_W 0x15f1c2107e9292a452121f8d00849c94a6b884bc88f5b142)) (_W 982591729783)) (_W 31442986168439)) (_W 0x871cb7a212122c42021fe4002da531a12049046a2d2d))))))))))) (_C 2 (-1) (_W 4847793696943) (_C 3 0 (_W 7687000191) (_C 1 (-1) (_W 569738260583) (_C 12 0 (_W 0xf4642b8eba52548a4243f1a01592058b845e6832ae490b30) (_C 4 0 (_W 0xd38e3a0a809797008a50e4080107ef41a99c727cfac599512e6e40b8a507eb4038c90) (_J 39 (_J 39 (_W 17363119) (_J 39 (_J 39 (_W 139494) (_W 17264839)) (_J 39 (_W 17396031) (_J 39 (_J 39 (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37878632695) (_W 0x57c7c9292a452139480d00849c94a6b888bc88f5c922)) (_W 982725947511)) (_W 31447281135735)) (_W 0x1ca7a412122c420387864002da531a0a049046a2e4c)) (_W 141024)) (_J 39 (_C 12 1 (_W 0x4385d21a42c4245884043fc80051d06e4a051549158113c69143b0) (_C 1 0 (_W 4429967655) (_C 0 3 (_W 0x43727b82b9426) (_C 2 0 (_C 7 (-1) (_C 1 2 (_W 0x5081d019f2c5d2baa2c4245884043fc800b3560fd5855250a8be94869143b0) (_C 17 8 (_W 0x2d0109994344389331049040a0e890a) (_J 30 (_J 30 (_J 30 (_W 37881778423) (_W 982725947511)) (_W 18278928379967)) (_C 18 9 (_W 0x422a1223ad4091621010ff20492d39a569a913c69142b0) (_W 0x20c37a4a4a9148487e34021272408b6c5e447ae490a90))))) (_C 1 2 (_W 0x408644f8e20847e9495229090fc6804759507e8c33d5972490b30) (_J 30 (_J 30 (_J 30 (_W 37881778423) (_W 982725947511)) (_W 18278928379967)) (_W 0x72326376a24a9148487e3403008f6f44fcaab2a490a10)))) (_W 0x15f1c4f49495229090fc680424e4a535c445e447ae490a90))))) (_W 140259)))))) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37878632695) (_W 0x57c7c9292a452138688424e4a535c445e447ae490a90)) (_W 982725947511)) (_W 31447281135735)) (_C 20 0 (_W 0xa4653d20909162101d9200b694c682812411a8a2b870) (_C 12 3 (_W 0xa4e53d28909162101d9200b6e0e0502482351725970) (_C 1 1 (_W 4430000423) (_C 0 3 (_W 0x43b27b82b9426) (_W 0x13213d252548a4270d10849c9022da3cf223d5832490a90))))))))))))) (_J 45 (_J 24 (_J 24 (_W 4357216) (_C 2 (-1) (_W 4847793696943) (_C 3 0 (_W 7687000191) (_C 1 1 (_W 568395624743) (_C 17 7 (_C 19 2 (_C 16 0 (_C 4 0 (_W 0x1a71d95012f2e0114a1c810e802cf41a99c727cfa1f9512e6e40b8a55162b4038c90) (_W 0x5e8b38e4a809797008a50e408740167a0d87cfa1f9512e6e40b8a55162b4038c90)) (_W 0x20c028a45d409162121d902496e2c492ba8296d29480a)) (_W 0xa40c01be12309f)) (_W 0xd4240d1c8c909162121d902496e12034d3422395941b0)))))) (_C 2 (-1) (_W 4847927914671) (_C 3 0 (_W 7688048767) (_C 1 1 (_W 568529842471) (_C 0 3 (_W 0x42727f82b9426) (_C 2 0 (_W 0x33e3882197d1d292a4525386805649507e8cf223d5972490b30) (_W 0x6bc7397d1d292a45253868056514b845e447ae490b30))))))) (_J 44 (_J 24 (_J 24 (_W 4357216) (_C 1 1 (_W 568261407015) (_C 17 7 (_C 16 0 (_C 19 2 (_C 4 0 (_W 0xd38ecaa0114a1c810e8720055e835338e4f9f43f2a25d0b8a55162b4038c90) (_W 0x2f419c7455008a50e4087439002af41b0f9f43f2a25d0b8a55162b4038c90)) (_W 0xa48801be12309f)) (_W 0x558e4f474a4a91490609a3402b240b1704bc88f5b142)) (_W 0x1a849c8c90916212101b902496e12034d23b95941b0)))) (_C 1 1 (_W 568395624743) (_C 0 3 (_W 582312333024294) (_W 0xc10c9021d1d292a4529346805648107e8cf223d5972490b30)))) (_W 70369935978703)))))
private theorem cutR78x3x1 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x3x1F):False:=
 _goL 32 7 ctx cutR78x3x1F cutR78x3x1U 53 h (by decide +kernel)
private def cutR78x3x2F:List Formula:=[(_p _v16),(_p (_a (_m (-1) _v13) _v16)),(_p _v13),(_p _v21),(_p (_a (_a (_m (-1) _v16) (_m (-1) _v21)) (_n 1))),(_p _v14),(_p (_a (_m (-1) _v14) (_n 1))),(_p (_a (_a _v19 (_m (-1) _v14)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v19) _v14) (_m 2 _v0))),(_p _v19),(_p (_a _v17 _v16)),(_p (_a (_a (_a (_a (_m (-4) _v21) (_m 3 _v16)) (_m (-1) _v13)) (_m 2 _v17)) (_m (-1) _v22))),(_p _v12),(_p _v23),(_p (_a _v15 (_m (-8) _v3))),(_p (_a (_m (-1) _v15) (_m 8 _v3))),(_p (_a _v23 (_m (-8) _v5))),(_p (_a (_m (-1) _v23) (_m 8 _v5))),(_p (_a (_a (_a (_a (_m 4 _v20) (_m (-1) _v23)) (_m (-1) _v17)) _v19) (_m (-1) _v22))),(_p (_a (_a (_a (_a (_m (-4) _v20) _v23) _v17) (_m (-1) _v19)) _v22)),(_p (_a _v15 (_n (-4)))),(_p _v23),(_p (_m (-1) _v23)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v14 (_n (-1)))) (_p (_a (_m (-1) _v14) (_n 1))))),(_p (_a (_a _v17 (_m (-1) _v19)) _v22)),(_p (_a (_a (_m (-1) _v17) _v19) (_m (-1) _v22))),(_p (_a (_m (-2) _v4) _v7)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_p (_a _v19 (_n (-2))))),(_p _v20),(_p (_m (-1) _v20)),(_p (_a (_n (-1)) _v18)),(_al (_p (_a (_a (_a (_a (_m (-1) _v12) (_m (-2) _v15)) _v22) _v19) (_m 4 _v18))) (_p (_a (_a (_a (_m (-2) _v15) _v19) _v16) (_m 8 _v18)))),(_al (_p (_m (-1) _v15)) (_p (_a (_m (-1) _v16) _v14))),(_p (_a _v15 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v15) (_m 16 _v2)) (_n 8))),(_p (_a _v12 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v12) (_m 2 _v1)) (_n 1))),(_p (_a _v18 (_m (-2) _v4))),(_p (_a (_a (_m (-1) _v18) (_m 2 _v4)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-26) _v16)) (_m 3 _v13)) (_m 16 _v21)) (_m (-7) _v17)) (_m (-6) _v19)) (_m (-3) _v14)) (_m 8 _v22)) _v15) (_m (-4) _v1)) (_m (-4) _v7)) (_m (-80) _v2)) (_m (-8) _v6)) (_m 2 _v9)) (_m (-2) _v11)) (_m (-15) _v10)) (_m (-2) _v8))),(_p _v6),(_al (_al (_p (_m (-1) _v15)) (_al (_al (_p (_a (_n (-2)) _v14)) (_p (_m (-1) _v14))) (_al (_p (_m (-1) _v12)) (_al (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))) (_al (_p (_a (_n (-1)) _v21)) (_p (_a (_n (-1)) (_m (-1) _v21)))))))) (_p (_a _v6 (_n (-1))))),(_p (_a (_m (-1) _v9) (_n 1))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v13 (_n (-1)))) (_p (_a (_m (-1) _v13) (_n 1))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v17 (_n (-6)))) (_p (_a (_m (-1) _v17) (_n 6))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v19 (_n (-7)))) (_p (_a (_m (-1) _v19) (_n 7))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v22 (_n (-13)))) (_p (_a (_m (-1) _v22) (_n 13))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v15 (_n (-8)))) (_p (_a (_m (-1) _v15) (_n 8))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v12 (_n (-4)))) (_p (_a (_m (-1) _v12) (_n 4))))),(_p _v11),(_al (_al (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-1)) _v21)) (_p (_a (_n (-1)) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-8)) _v19)) (_p (_a (_n 6) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-2)) _v14)) (_p (_m (-1) _v14))) (_al (_al (_p (_a (_n (-13)) _v22)) (_p (_a (_n 11) (_m (-1) _v22)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-4)) _v12)) (_p (_a (_n 2) (_m (-1) _v12))))))))))) (_p (_a _v11 (_n (-1))))),(_p _v10),(_al (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-7)) _v19)) (_p (_a (_n 5) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))))))) (_p (_a _v10 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-6)) _v19)) (_p (_a (_n 4) (_m (-1) _v19)))) (_al (_al (_p (_a (_n (-12)) _v22)) (_p (_a (_n 10) (_m (-1) _v22)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12))))))))) (_p (_a _v8 (_n (-1)))))]
private def cutR78x3x2U:UProof:=(_J 48 (_C 2 (-1) (_W 4847525359783) (_J 31 (_C 4 0 (_W 0x15a031e590229439020041fbd0686a2053b0a81740e0fc98255162b4038c90) (_W 0x3913e39495229090fc680424a61323a33b4645405c504970)) (_C 4 1 (_C 3 0 (_W 7689093247) (_C 4 0 (_W 0x17a09e3b091621010ff20074425a8b120a2b811086d294809c8) (_C 9 (-1) (_W 0x108c85a6122c4223e40825a1fa42457490848280b2a0830) (_C 1 (-1) (_W 570140913767) (_W 0x149c85a6122c42021fe411a1fa424574a48280b2a0830))))) (_W 0x391b44245884043fc810481fa424670848280b2a0830)))) (_J 47 (_C 2 (-1) (_W 4847659577511) (_J 31 (_W 0x53c74122c420a03b20092184486c047484c2a0810) (_W 0x67c7492a45212138680464a61323237e44415c504970))) (_J 31 (_W 0x1091621051181390049096a224346f484c2a0810) (_W 0xa4a91484802892340232524091323237e44415c504970))))
private theorem cutR78x3x2 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x3x2F):False:=
 _goL 32 7 ctx cutR78x3x2F cutR78x3x2U 55 h (by decide +kernel)
private def cutR78x3x3F:List Formula:=[(_p _v16),(_p (_a (_m (-1) _v13) _v16)),(_p _v13),(_p _v20),(_p (_a (_a (_m (-1) _v16) (_m (-1) _v20)) (_n 1))),(_p _v14),(_p (_a (_m (-1) _v14) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v14)) (_m (-2) _v0))),(_p (_a (_a (_m (-1) _v18) _v14) (_m 2 _v0))),(_p _v18),(_p (_a _v17 _v16)),(_p (_a (_a (_a (_a (_m (-4) _v20) (_m 3 _v16)) (_m (-1) _v13)) (_m 2 _v17)) (_m (-1) _v21))),(_p _v12),(_p _v22),(_p (_a _v15 (_m (-8) _v3))),(_p (_a (_m (-1) _v15) (_m 8 _v3))),(_p (_a _v22 (_m (-8) _v5))),(_p (_a (_m (-1) _v22) (_m 8 _v5))),(_p (_a (_a (_a (_a (_m 4 _v19) (_m (-1) _v22)) (_m (-1) _v17)) _v18) (_m (-1) _v21))),(_p (_a (_a (_a (_a (_m (-4) _v19) _v22) _v17) (_m (-1) _v18)) _v21)),(_p (_a (_a _v7 _v19) (_m (-2) _v4))),(_p (_a _v15 (_n (-4)))),(_p _v22),(_p (_m (-1) _v22)),(_al (_al (_p (_a (_n (-2)) _v20)) (_p (_m (-1) _v20))) (_bo (_p (_a _v14 (_n (-1)))) (_p (_a (_m (-1) _v14) (_n 1))))),(_p (_a (_a (_a _v21 (_m (-2) _v15)) (_m (-1) _v12)) _v18)),(_p (_a (_a (_a (_m (-1) _v21) (_m 2 _v15)) _v12) (_m (-1) _v18))),(_p (_a (_a (_a (_m (-1) _v21) (_m 2 _v18)) _v16) (_m (-4) _v20))),(_p (_a (_a (_a (_a (_a (_m (-5) _v21) (_m 4 _v15)) (_m 4 _v18)) (_m (-2) _v14)) (_m 5 _v16)) (_n 2))),(_al (_al (_p (_a (_n (-2)) _v20)) (_p (_m (-1) _v20))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_al (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_p (_a (_n 7) (_m (-1) _v18)))) (_p (_a (_a (_a (_m (-1) _v21) _v18) (_n 4)) _v16))),(_al (_p (_m (-1) _v15)) (_p (_a (_m (-1) _v16) _v14))),(_p (_a _v15 (_m (-16) _v2))),(_p (_a (_a (_m (-1) _v15) (_m 16 _v2)) (_n 8))),(_p (_a _v19 (_m (-2) _v4))),(_p (_a (_a (_m (-1) _v19) (_m 2 _v4)) (_n 1))),(_p (_a _v12 (_m (-2) _v1))),(_p (_a (_a (_m (-1) _v12) (_m 2 _v1)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-26) _v16)) (_m 3 _v13)) (_m 16 _v20)) (_m (-7) _v17)) (_m (-6) _v18)) (_m (-3) _v14)) (_m 8 _v21)) _v15) (_m (-4) _v1)) (_m (-4) _v7)) (_m (-80) _v2)) (_m (-8) _v6)) (_m 2 _v9)) (_m (-2) _v11)) (_m (-15) _v10)) (_m (-2) _v8))),(_p _v6),(_al (_al (_p (_m (-1) _v15)) (_al (_al (_p (_a (_n (-2)) _v14)) (_p (_m (-1) _v14))) (_al (_p (_m (-1) _v12)) (_al (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))) (_al (_p (_a (_n (-1)) _v20)) (_p (_a (_n (-1)) (_m (-1) _v20)))))))) (_p (_a _v6 (_n (-1))))),(_p (_a (_m (-1) _v9) (_n 1))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v13 (_n (-1)))) (_p (_a (_m (-1) _v13) (_n 1))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v17 (_n (-6)))) (_p (_a (_m (-1) _v17) (_n 6))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v18 (_n (-7)))) (_p (_a (_m (-1) _v18) (_n 7))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v21 (_n (-13)))) (_p (_a (_m (-1) _v21) (_n 13))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v15 (_n (-8)))) (_p (_a (_m (-1) _v15) (_n 8))))),(_al (_p (_m (-1) _v9)) (_bo (_p (_a _v12 (_n (-4)))) (_p (_a (_m (-1) _v12) (_n 4))))),(_p _v11),(_al (_al (_al (_p (_a (_n (-1)) _v16)) (_p (_a (_n (-1)) (_m (-1) _v16)))) (_al (_al (_p (_a (_n (-1)) _v20)) (_p (_a (_n (-1)) (_m (-1) _v20)))) (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-8)) _v18)) (_p (_a (_n 6) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-2)) _v14)) (_p (_m (-1) _v14))) (_al (_al (_p (_a (_n (-13)) _v21)) (_p (_a (_n 11) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-4)) _v12)) (_p (_a (_n 2) (_m (-1) _v12))))))))))) (_p (_a _v11 (_n (-1))))),(_p _v10),(_al (_al (_al (_p (_a (_n (-8)) _v17)) (_p (_a (_n 6) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-2)) _v12)) (_p (_m (-1) _v12))))))) (_p (_a _v10 (_n (-1))))),(_p _v8),(_al (_al (_al (_p (_a (_n (-2)) _v13)) (_p (_m (-1) _v13))) (_al (_al (_p (_a (_n (-7)) _v17)) (_p (_a (_n 5) (_m (-1) _v17)))) (_al (_al (_p (_a (_n (-6)) _v18)) (_p (_a (_n 4) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-12)) _v21)) (_p (_a (_n 10) (_m (-1) _v21)))) (_al (_al (_p (_a (_n (-9)) _v15)) (_p (_a (_n 7) (_m (-1) _v15)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12))))))))) (_p (_a _v8 (_n (-1)))))]
private def cutR78x3x3U:UProof:=(_J 47 (_C 2 (-1) (_W 4847525294255) (_C 3 0 (_W 7685951615) (_C 1 (-1) (_W 569469857895) (_C 4 1 (_C 19 1 (_W 0x2a6392a025e5a0229439020041fbd06a2a27c1ff61512e6e40b874255162b4038c90) (_C 4 0 (_W 4429934879) (_C 7 (-1) (_C 0 2 (_J 53 (_J 53 (_J 53 (_W 147030049) (_W 0x2c6383a1749233c7250122c42021fe411b508831aa4a15884419d11964ae3b)) (_J 53 (_J 53 (_W 0x52f2468847a44f30c2003090e) (_W 0x210919a19e312402b84206b)) (_J 53 (_J 53 (_W 141998529574) (_W 0x11a2533c20ae1207e06b)) (_J 53 (_J 53 (_W 0x1487e19e12e121206b) (_W 0x4346886f82b848c26)) (_J 53 (_J 53 (_W 0x310fc2678419c6525206b) (_W 7668461687)) (_J 53 (_W 0x245668b4c7134578de9a9686b) (_W 18116711))))))) (_W 0xa88e0e85d2489f1c850b108087f9046d3639354942b0a8e5bf1724963929)) (_C 2 0 (_J 51 (_J 51 (_J 51 (_J 29 (_J 29 (_W 4398176) (_C 18 6 (_W 0x86ed0485a4102c05884043fc813516b1a11d272d2321f95941b0) (_W 0x21b35020380b108087f900094a2d634835263221f95941b0))) (_C 18 6 (_W 0x43b246983fa68cc30806f) (_J 24 (_J 24 (_W 4357216) (_W 0x2342a37c759c11102c42021fe4002c9b748d012403795941b0)) (_W 0x11a1d023e593a1758245884043fc80059b5480625154942a4794130)))) (_J 31 (_W 17100975) (_W 0x2afe589a03365833f2f04300e05884043fc8005ae0e7d91910a671d0cf9619c717ce90d229))) (_J 51 (_J 51 (_C 0 3 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 0x845f0570ff047)) (_J 40 (_W 0x18811f2c9d0ba496104c0588407030c821b54806554942a2b9714130) (_J 40 (_J 40 (_W 0x1511c19f965dc7022e5e021b4128720400b408e1e8340134c1e071024cca2c70cc2bbf34f1d0b1) (_W 141280)) (_J 40 (_W 0x9923a175824588407350c8005b68700aaa4a1515c18e614010) (_W 140515)))))) (_J 49 (_J 49 (_J 49 (_W 0x2343684f482a0a414824270d10849c912814dc88f5596922) (_W 143584)) (_J 49 (_J 49 (_W 0x9923a17582458350080ec9005b68700aaa4a1515c18e614010) (_W 142819)) (_J 49 (_J 49 (_J 29 (_J 29 (_W 4398176) (_W 0xc6cd408681601c0203b24012945ac6906a4c64617141b0)) (_W 0x3d11023e593a175820980b1080ec90059b54806554942a2b9714130)) (_W 0x1711c29f96454cb059e5e020cc384a1c2a0e0080167a2d004db0785c4092c8e859cb0b2387e2caf9954)) (_J 49 (_J 49 (_W 142199823398) (_W 135567)) (_J 49 (_J 49 (_W 142054) (_W 18192962711623)) (_J 49 (_J 49 (_W 0xb88e14fcb4f58081104a1c2a0e0080167a2d004db0785c40935150687e2caf9954) (_J 29 (_J 29 (_W 4398176) (_W 0x18a3a175820880b00e0101d9200b6b1a41554942a2b97141b0)) (_W 0x3d11023e593a175820980b1080ec90059b54806554942a2b9714130))) (_J 49 (_J 49 (_W 4846451683599) (_W 7735439479)) (_J 49 (_W 0xfb8ede995796808a50e150700400b3d1680267d0b9250e5a8a8362a8e8593d8e798954) (_J 29 (_J 29 (_W 4398176) (_W 0xc40cf964e85d6085602c038040764802d598d216554942a2b97141b0)) (_W 0x3d11023e593a175820980b1080ec90059b54806554942a2b9714130)))))))))) (_J 29 (_J 29 (_W 4398176) (_W 0x5447067e59771c08b978086d04a1c01102cf45a009a60ed3c701c4093328b1c330aefd858510)) (_W 0x3d11023e593a175820980b0090ec90059b54806554942a2b9714130)))) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 142837210149)) (_J 29 (_J 29 (_W 4398176) (_W 0x14a3a1758245884043fc8005b50701a41554942a2f84b594010)) (_W 0x10e174067cb2742eb048b108087f9000b56c2caa928545f4a2ac069143b0)))) (_W 142065630245)) (_J 51 (_J 51 (_J 49 (_J 49 (_J 49 (_W 0x267e58920ee381172f010da09438811c010020fde8340134c1e071024cca2c70cc2f9b24f1d0b1) (_W 143584)) (_J 49 (_J 49 (_J 29 (_J 29 (_W 4398176) (_W 17428719)) (_W 0x4180af967e8538fa23a2386d088887e740a22dbaa501e45c94c705c47f43f0)) (_W 142819)) (_J 49 (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x447cb0b40e85d24b082602c42038186410daa4032aa4a1517c6a94130) (_J 40 (_J 40 (_W 0xa5cd408681601c02039d864002528b706a4c646850d229) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x83015f2cfd0a71f4474471888eda0740a22dbaa501e45c94c705c47f43f0)) (_W 140515)))))) (_J 29 (_J 29 (_W 4398176) (_W 0xa5cd408681601c0203b24012945ac6906a4c64686941b0)) (_W 0xf408f961681d0bac104c058840764802cdaa4032aa4a1517c6a94130))) (_W 0x337e58611c13f96149cbc04234709438811c010020fde834013b41e3b1025483a2932c520e2fcf24f1d0b1)) (_J 49 (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x8cf964e85d24b082816094020385864115b0b2aa4a151dc69143b0) (_J 40 (_J 40 (_W 0x7684f48c85201412139480d00849c912814dc88f5c922) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x4380cf964e85d608281609402021fe4002d5b0b2aa4a151dc69143b0)) (_W 140515)))))) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 17395959)) (_J 29 (_J 29 (_W 4398176) (_W 0x2742eb04140b008080ec9005b50701a41554942a4794010)) (_W 0x87019f2c9d0bac10502c128040764802d5b0b2aa4a151dc69143b0)))) (_W 18184372809791)) (_J 49 (_J 49 (_W 142054) (_W 135567)) (_J 49 (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x15a0113c208e60e09703f) (_J 40 (_J 40 (_W 0x4cfcb1241dc7022e5e021b4128720400b408e1e8340134c1e071024cca2c70cc2f9b24f1d0b1) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x4236867288edc9a0095e4)) (_W 140515)))))) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 0x54fcb4f58085f04a1c2a0e0080167a2d004db074ec4b88126a2a0d0fc5b154)) (_W 0x73020a05844040764802725aaac352481488e1a8))) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x447cb0b40e85d24b082602c42038186410daa4032aa4a1517c6a94130) (_J 40 (_J 40 (_W 0x5481d0bac1044058070080e7619000b6e0aaa4a1517c590d229) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x83015f2cfd0a71f4474471888eda0740a22dbaa501e45c94c705c47f43f0)) (_W 140515)))))) (_J 29 (_J 29 (_W 4398176) (_W 0x5481d0bac1044058070080ec9005b58d20aaa4a1517c5a941b0)) (_W 0xf408f961681d0bac104c058840764802cdaa4032aa4a1517c6a94130)))) (_J 49 (_J 49 (_W 4846451683599) (_W 7735439479)) (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 17068359) (_J 40 (_J 40 (_W 0x507cb3ae381f72f110521c430e0d811022da438fa1d044db878949a7597d8e358778f1d231) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 17232271)) (_W 140515)))))) (_J 29 (_J 29 (_W 4398176) (_W 0x141f2ceb8e07dcbc44148710c383604408b7d1e8226dc3b8f1c25269d65f638d623d18730)) (_W 17232271))) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x447cb0b40e85d24b082602c42038186410daa4032aa4a1517c6a94130) (_J 40 (_J 40 (_W 0x233e58ba0742eb042b01601c02039d864002d5b0b2aa4a1517d290d229) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x83015f2cfd0a71f4474471888eda0740a22dbaa501e45c94c705c47f43f0)) (_W 140515)))))) (_J 29 (_J 29 (_W 4398176) (_W 0x233e58ba0742eb042b01601c0203b24016acc690b2aa4a1517d2a941b0)) (_W 0xf408f961681d0bac104c058840764802cdaa4032aa4a1517c6a94130))))))))))) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x447cb0b40e85d24b082602c02438186410daa4032aa4a1517c6a94130) (_J 40 (_J 40 (_W 0x4cfcb1241dc7022e5e021b4128700440b408e1e8340134c1e071024cca2c70cc2f9b24f1d0b1) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x83015f2cfd0a71f4474470898eda0740a22dbaa501e45c94c705c47f43f0)) (_W 140515)))))) (_J 29 (_J 29 (_W 4398176) (_W 0x133f2c490771c08b978086d04a1c01102cf45a009a60ed3c701c4093328b1c330be6d458510)) (_W 0xf408f961681d0bac104c058048764802cdaa4032aa4a1517c6a94130)))) (_W 142821)) (_J 51 (_J 51 (_W 4846183313679) (_W 7701950583)) (_J 51 (_C 1 0 (_W 568529973551) (_C 17 6 (_J 31 (_W 17100975) (_W 0x2c03957f2c4d019b2c19f978245884043fc8005ae0e7d91910a671d0cf9619c717ce90d229)) (_C 9 (-6) (_J 29 (_J 29 (_W 4398176) (_C 0 3 (_W 0x428242b0cd871ca78e9200a452238d00a4b1c8135a64c91e60407a4744490) (_W 0x520203b4d409162111f20012945ac6906a4c64684b5941b0))) (_W 17265055)) (_C 6 1 (_C 18 6 (_W 0x2146c91a60fe913cc30806f) (_C 0 3 (_J 29 (_J 29 (_W 4398176) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 18145550004295)) (_J 40 (_W 17133895) (_J 40 (_J 40 (_W 0xc4350769a8122c42038d864002528b58d20d498c8c2e29) (_W 141280)) (_J 40 (_W 17133807) (_W 140515)))))) (_J 49 (_J 49 (_J 49 (_W 0xc4350769a8122c0d8040764802528b58d20d498c8c2e29) (_W 143584)) (_J 49 (_J 49 (_W 17428719) (_W 142819)) (_J 49 (_J 49 (_W 0x621a27cd4091601c0203b24012945ac6906a4c64617141b0) (_W 17265039)) (_J 49 (_J 49 (_W 142367595558) (_W 17363343)) (_J 49 (_J 49 (_W 142054) (_W 18144342339655)) (_J 49 (_J 49 (_W 0x859b21f837a48721026) (_W 0x1881a694742e9ad2091602c0203b248d6356a928562697141b0)) (_J 49 (_J 49 (_W 4846451683599) (_W 7735439479)) (_J 49 (_W 0x1fd1da947a643e5a02294384f1c01002cf45a0099f34f1c1b2f22d4541b3aabf0e78a0b1) (_W 0x6209944246f8eb3824587404076490998d2ea12402b97141b0))))))))) (_W 0x1d209c998150bf1c4f0229438022059e8b51516e69e38c87e542fab61609438)))) (_W 17363359)) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 143004982309)) (_J 29 (_J 29 (_W 4398176) (_W 0xa43f3a1758245884043fc8005b50701a41554942a2f84b594010)) (_W 17363359))))) (_J 29 (_J 29 (_W 4398176) (_W 0x7244806dd11a4122c420223802b45ac691526ac22a1f95941b0)) (_W 17297823)))))) (_J 29 (_J 29 (_W 4398176) (_W 0x119f2c5d03a17492c20580b108087f9045663485955250a8be94559941b0)) (_W 17494255))))))) (_C 10 1 (_C 12 1 (_J 24 (_J 24 (_W 4357216) (_W 0x10e233e58ba0742eb040b208087f9000b56c2c46855250a8be94559941b0)) (_W 0x7a447cb0b40e85d6081641010ff200166d52018930aa4a1517c6a94130)) (_C 1 0 (_W 4430065967) (_C 17 6 (_J 31 (_W 17100975) (_W 0xaa0e3290fcb0e4054cb056e5e485249090fc6806268e7591300b561d0ad9615870fe2c983f)) (_J 29 (_J 29 (_W 4398176) (_W 0x224021fdd11a4102c82021fe4002b45ac691526ac22a1f95941b0)) (_W 139783))))) (_W 0x45884e5258584043fc823600624803f2b0c6030))) (_W 0x5dfcb835e585f1dcd11672ccd09a0fefc707484dcbc1c9ca2f8e6ca590720dc3d611ce50763c238))) (_C 19 2 (_C 18 6 (_J 31 (_W 17100975) (_C 16 0 (_W 0x943466cd1de5c1710105007e902) (_W 0x738a98e0a995012f2d0114a1c810020fde8361f116bdc5cdc8170e84a0fd68072))) (_C 2 0 (_C 7 2 (_C 0 3 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 18282317869127)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 0x31233e58562929452c245884070b0c822b31a42caaea2b97141b0)) (_W 17133807)) (_J 40 (_J 40 (_W 0x2449281500a0fe2638c4473b03a051162da21fb634872ec484a) (_W 141280)) (_J 40 (_W 0x409e6cd0ef51dcb82e2020a04d2d2522) (_W 140515)))))) (_W 0x2449281500a0fe2638c4471d1288b16d10fdb1a439762424bb0)) (_C 12 2 (_J 29 (_J 29 (_W 4398176) (_W 0x4385d119f2d24a55091621010ff20016acc690b2aba8be94559941b0)) (_W 0x438dd119f2d24a55091621010ff20016ad85955d45f4a2ac069143b0)) (_C 17 5 (_W 0x5d8ed40a2b562638c4443f3a051162da2b2f21fa135a2fc6e80f2) (_J 29 (_J 29 (_W 4398176) (_W 0x4481128260d2091621010ff20016d63480feac22a1f95941b0)) (_W 135703))))) (_W 0x2144981508f131c62221f9d0288b16d10fdb1a43af4a424bb0)) (_W 0x8ef96038278e0e99d30a2b2390a0141fcd088ce5c550a8142b522294038eb0))) (_C 2 0 (_C 7 3 (_C 0 2 (_W 0x2a23a4a096913e3a091621010ff208da6c726aeb0a8e5bf1724963929) (_J 51 (_J 51 (_J 51 (_J 29 (_J 29 (_W 4398176) (_W 0x2957402069040901621010ff20014a2d63480feac22a1f95941b0)) (_J 24 (_J 24 (_W 4357216) (_W 0x52ae8040d2081202c42021fe4002945b82356ac22a1f95941b0)) (_W 0xf42d111f2c250487e122c42021fe4002cdaa403126157517c6a94130))) (_J 31 (_W 17100975) (_W 0x668abf96067cb090fc2180702c42021fe4002d7073ec8c885338ed9c717ce90d229))) (_J 51 (_J 51 (_C 0 3 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 0x846f0570ff047)) (_J 40 (_W 0x62847cb09412d2c20980b1080e06190436a900caaea2b9714130) (_J 40 (_J 40 (_W 0x1511d19f9622c70541f810da0943902005a0470f41a009a60f038812666cc2bbf34f1d0b1) (_W 141280)) (_J 40 (_W 0x132694121f848b1080e6a19000b6d0e01557515c18e614010) (_W 140515)))))) (_J 49 (_J 49 (_J 49 (_W 0x234b68e43f482a0a414824270d1084b128148ef5596922) (_W 143584)) (_J 49 (_J 49 (_W 0x132694121f848b06a0101d9200b6d0e01557515c18e614010) (_W 142819)) (_J 49 (_J 49 (_W 0x631286a04005874040764802725b52021f86061714130) (_W 0xaa8e8dfcb1de382a0fc082b0e12871bc0080167a2d004d407824409653ca0fca94356a)) (_J 49 (_J 49 (_W 142266932262) (_W 135567)) (_J 49 (_J 49 (_W 142054) (_W 18201552646215)) (_J 49 (_J 49 (_W 0x2aa3a37f2c9527a8040c8250e37801002cf45a008951501e091020fdb1a4a94356a) (_W 0xc5a50487e100405874040764802db5202aaea2b9714130)) (_J 49 (_J 49 (_W 4846451683599) (_W 7735439479)) (_J 49 (_W 0x3f53337c7492a410824270d1084b0291013215d29553512262) (_W 0x62847cb094121f84130161d0101d9200b36a900caaea2b9714130))))))))) (_J 29 (_J 29 (_W 4398176) (_W 0x5447467e588b1c1507e04368250e0088167a2d004d30769e380e204999b30aefd858510)) (_W 0x7a22847cb094121f84130160121d9200b36a900caaea2b9714130)))) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 142904319013)) (_J 29 (_J 29 (_W 4398176) (_W 0x29694121f848b108087f9000b6a0e03482aaea2f84b594010)) (_W 0x21c2e90cf96128243f091621010ff20016ad85955d45f4a2ac069143b0)))) (_W 142166293541)) (_J 51 (_J 51 (_J 49 (_J 49 (_J 49 (_W 0x3244cfcb116382a0fc086d04a1c408e0080107ef41a009a60f038812666cc2f9b24f1d0b1) (_W 143584)) (_J 49 (_J 49 (_J 29 (_J 29 (_W 4398176) (_W 17428719)) (_W 0x10642be58531c0507f11d11c36844443f3a05116dd5280f22e65c47f43f0)) (_W 142819)) (_J 49 (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x15a223e584a09696104c0588407030c821b54806557517c6a94130) (_J 40 (_J 40 (_W 0x5296a04140b0060101c9c320012345b42021fa62447ca29) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x20c857cb0a6380a0fe23a238c4476d03a05116dd5280f22e65c47f43f0)) (_W 140515)))))) (_W 0x29435020a05854040764802725b4a021f860482784110)) (_W 0x2c2399bf2c149960a83f0211a384a1c408e0080107ef41a009da0f1d8812a41dd20e2fcf24f1d0b1)) (_J 49 (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x233e584a0969610502c12804070b0c822b61655751dc69143b0) (_J 40 (_J 40 (_W 0x768e43f48c85201412139480d0084b128148ef5c922) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x87219f2c250487e10502c12804043fc8005ab61655751dc69143b0)) (_W 140515)))))) (_W 0x3b44a93d40203c12870ac0080167a2d0044a8a7408107ed8d25423b4ef0)) (_W 18197257711679)) (_J 49 (_J 49 (_W 142054) (_W 135567)) (_J 49 (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x1095a15c208e60e09703f) (_J 40 (_J 40 (_W 0x64899f9622c70541f810da0943902005a0470f41a009a60f038812666cc2f9b24f1d0b1) (_W 141280)) (_J 40 (_W 0x729fc789110a409824272501a01093b440b243f1a83445847e9a8) (_W 140515)))))) (_W 0x237e591a4b532108650561919cb45232468cd4a9c87e98923423a4970)) (_J 29 (_J 29 (_W 4398176) (_W 0x549250487e104405807008087f9000b6b1a41557517c5a941b0)) (_W 0xf42d111f2c250487e104c05884043fc80059b54806557517c6a94130))) (_J 49 (_J 49 (_W 4846451683599) (_W 7735439479)) (_J 49 (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 17068359) (_J 40 (_J 40 (_W 0xfd09a0fce8248e2cc70e40e81d6ae1c2f8e0281d3ca84c848913220fd7b65229) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 17297807)) (_W 140515)))))) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 0x4a81542af2d010be09438541c01002cf45a0099f27b1c9724a1cb5b62a8e85b154)) (_W 0x12a090fc20a058840764802daaa8a029ada1f82784030))) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x15a223e584a09696104c0588407030c821b54806557517c6a94130) (_J 40 (_J 40 (_W 0x6e88cf96128243f085602c03804073b0c8005ab616557517d290d229) (_W 141280)) (_J 40 (_W 0x22be58531c0507f11d11c01844476d03a05116dd5280f22e65c47f43f0) (_W 140515)))))) (_W 0x15a223e584a090fc20980b0e8080ec90059b54806557517c6a94130)))))))))) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 17133895)) (_J 40 (_W 0x15a223e584a09696104c0580487030c821b54806557517c6a94130) (_J 40 (_J 40 (_W 0xe11ff1c1502a0fc085504a1c01102ca8387a0d004dfa248126b687e2cd39154) (_W 141280)) (_J 40 (_J 29 (_J 29 (_W 4398176) (_W 17133807)) (_W 0x20c857cb0a6380a0fe23a23844c76d03a05116dd5280f22e65c47f43f0)) (_W 140515)))))) (_J 29 (_J 29 (_W 4398176) (_W 0x192267e588b1c1507e04368250e0088167a2d004d30769e380e204999b30be6d458510)) (_W 0x1e85a223e584a090fc20980b0090ec90059b54806557517c6a94130)))) (_W 142821)) (_J 51 (_J 51 (_W 4846183313679) (_W 7701950583)) (_J 51 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 568798409007) (_C 17 6 (_J 31 (_W 17100975) (_W 0x6f8ad137f2c7f8e121f848b108087f9000bce32c4680910ada7b42f8d529)) (_C 9 (-4) (_C 0 3 (_W 0x10a090ac3332a1c729e3a480291488e3402ba88135a661e60407a4744490) (_W 0x290101d52a6a048b1088f900093a2d634821fc64684b5941b0)) (_C 18 6 (_W 0x109047c91a60fe913cc30806f) (_C 0 3 (_J 49 (_J 49 (_J 49 (_W 0x310d21d52a6a048b03601010ff20012745ac69043f8c8c2e29) (_W 143584)) (_J 49 (_J 49 (_W 17428719) (_W 142819)) (_J 49 (_J 49 (_W 0x188687e95350245807008087f900093a2d634821fc64617141b0) (_W 17330575)) (_J 49 (_J 49 (_W 142401149990) (_W 17396111)) (_J 49 (_J 49 (_W 142054) (_W 18144476557383)) (_J 49 (_J 49 (_W 0x42811f21f837a48721026) (_W 0x3103492d28262d2091602c02021fe411ac6ad5d62697141b0)) (_J 49 (_J 49 (_W 4846451683599) (_W 7735439479)) (_J 49 (_W 0x22225a66a5509bcb40452870a838020041fbd0680267cd3c706c928715d347b10394b1e0b1) (_W 0xc42b24a19f2c250487e122c05804043fc822b31a42caaea2b97141b0))))))))) (_J 40 (_J 40 (_W 17395887) (_J 40 (_J 40 (_W 139750) (_W 18145684222023)) (_J 40 (_W 17133895) (_J 40 (_J 40 (_W 0x621a43aa54d409160121c6c320012745ac69043f8c8c2e29) (_W 141280)) (_J 40 (_W 17133807) (_W 140515)))))) (_W 0x74827166054afc72541f8114a1c01102cf45b1b9a78e324fab61609438))) (_J 30 (_J 30 (_J 30 (_W 37879685367) (_W 982591729783)) (_W 143038536741)) (_W 0x1487e94121f848b108087f9000b6a0e03482aaea2f84b594010)))))))) (_W 17232287)) (_J 29 (_J 29 (_W 4398176) (_W 0x6e88cf9612825a5840b01621010ff208acc690b2aba8be94559941b0)) (_W 17494255))))))) (_C 12 1 (_W 0xf42d111f2c250487e102c82021fe4002cdaa4032aba8be3449994130) (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 4430098735) (_W 0x16a0d483e58fb1c3507e4421874440883ffa1d8dc3b8f1c25269d67ac37a90ed18730))) (_W 131599))))) (_J 51 (_J 51 (_J 51 (_W 0x29a35022a05884043fc8004e4b694043f0c0929584110) (_J 31 (_W 17100975) (_W 0xa40bf961fc7896107c05884043fc822711e550d6b4d687f4929))) (_J 51 (_J 51 (_J 29 (_J 29 (_W 4398176) (_W 0x12a067e588b1c470206c12872040083f7a0d004d30769e380e204999b30defcc58510)) (_W 0x3d09023e584a11c20680b108087f9000b36a900caaea379594130)) (_W 0x2929512169040f01621010ff208da2ceaeb122394c5128c8)) (_J 51 (_J 51 (_W 0x2b40dfcb1ae388e342a83b8e4680d07fb432069af8f0482b01a564ec83f04f360a038) (_W 142821)) (_J 51 (_J 51 (_W 4846183313679) (_W 7701950583)) (_J 51 (_J 29 (_J 29 (_W 4398176) (_C 1 0 (_W 568664191279) (_W 0x16a0d4107cb1f6388e441a21872440883ffa1d8dc3b8f1c25269d67ac37a90ed18730))) (_W 17199519)) (_W 0x10a02be58531e053881e11c62221f9d02c6ea940791732e1bfa768f43f0)))))) (_W 0x4689d41a79194b2321fad04c2a891571710fc1a951c90430))) (_W 0x5dfcb2be3a1af2c2f8ee688b3966684d07f7e383a5ae3e0e4e5aca590720dc3d611ce50763c238)))))) (_C 2 0 (_W 0x257e5814f2e051591c8500a0fe68440528f1c248f0181b00a5048e8410def4128886d0) (_W 0xed1cb495229090fc680564c6013b223d6e48500990)))))) (_J 46 (_C 2 (-1) (_W 4847659511983) (_C 3 0 (_W 7687000191) (_C 1 1 (_W 568261407023) (_C 4 0 (_W 0x1a71c15012f2d8114a1c810e802cf41a99c727c1ff61512e6e40b8a55162b4038c90) (_J 30 (_J 30 (_J 30 (_C 2 0 (_W 37876539639) (_W 0x1da39892a45202138680564c6040433223d68120950)) (_W 982725947511)) (_J 31 (_W 17100975) (_C 7 (-1) (_W 0x13a17412073cb6122c422d8076411a558308e4495b1aa4a15984278d229) (_W 0x13a2741afcb61456472142c47015a6846291631c098965f9588e2beb8e8bb0512a)))) (_C 7 (-1) (_J 29 (_J 29 (_W 4398176) (_W 0x9d0ba0903442122c4243b208d4240690aa9285604472b28e8)) (_W 17199487)) (_C 19 2 (_W 0xa98e0a895012f2d8114a1c810e802cf41b0f83fee2e6e40b8a55162b4038c90) (_J 29 (_J 29 (_W 4398176) (_W 0x294125206884245884876411a8480d2155d604472b28e8)) (_W 17232255))))))))) (_J 43 (_J 30 (_J 30 (_J 30 (_W 17592567) (_W 17297655)) (_J 31 (_W 17264895) (_C 1 1 (_W 568127189295) (_C 19 2 (_W 0xc98e029c4c7188820be3a8b3a05414458f4674828145ba3714e0ffa8152) (_W 0x29412c2458845b0c24179024969560c2391256c6a922a3b8d229))))) (_C 1 1 (_W 568127189295) (_C 17 7 (_C 4 0 (_W 0xd38e4a98114a1c810e872404de835338e4f83fec2a25d0b8a55162b4038c90) (_J 31 (_W 17264895) (_C 18 8 (_C 7 (-1) (_W 0xc38e445cb0941242122c424282f208d25104c4cca2c70cc3b8d229) (_C 19 2 (_W 0x1931c050ce414e2638c44105f1d459d02c163db059ba3714e0ffa8152) (_W 0x316384a4a09210916212141790469288262666cc3b8d229))) (_W 0x10a190109110d2122c4302f208dcd424803f4d2a0890)))) (_J 29 (_J 29 (_W 4398176) (_W 0xd424842458848505e40925aaa0691523b95940d0)) (_W 17133951))))) (_J 45 (_C 1 1 (_W 568261407023) (_C 4 0 (_W 0xbd04c0916210088094bc811d1687e4496c694d2a0890) (_C 7 (-1) (_J 31 (_W 17264895) (_W 0xed8e06fcb0913c1e9048b108890dc8234ab21251374b7c71743b8d229)) (_J 29 (_J 29 (_W 0x292905cc245884440d00dc8235dd388de254a068832) (_C 19 2 (_W 0x14a0929410916212101224f208d63480feb2a1f95941b0) (_J 31 (_W 17264895) (_W 0x117f2c0510a09438fa5131c62008c69d02c1639c668212022be3b5f1c8fe9)))) (_W 17199487))))) (_J 42 (_J 31 (_W 17264895) (_W 0x1971c4d10916214de39a80ac8004a4b4ab212345523f8d229)) (_J 31 (_W 17264895) (_C 1 1 (_W 568529842479) (_W 0xe485292548a60904a1c248d00ac9022148a1fe47f5a4a039))))))))
private theorem cutR78x3x3 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutR78x3x3F):False:=
 _goL 32 7 ctx cutR78x3x3F cutR78x3x3U 54 h (by decide +kernel)
theorem liteRate78x3 {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (width:g=8->8<=r->w<=r+4+i)
 (node:0<g->i<=e)
 (src:g=0->e=1->i+v=0) :
 let Cr:=e8Cr i v e g a
 let Mk:=e8Mk b k r w g a
 let Pu:=e8Pu i v k r e w g a
 let Ou:=e8Ou k r e g a
 let M3:=e8M3 b k r w g a
 0<=(26)*(i)+(-3)*(b)+(-16)*(v)+(7)*(k)+(6)*(r)+(4)*(e)+(-8)*(w)+(-1)*(g)+(2)*(a-a%2)+(1)*(4*D)+(5)*(g-g%16)+(-1)*(if 0<g then e else 0)+(8)*(Cr)+(-2)*(Mk)+(2)*(Pu)+(15)*(Ou)+(2)*(M3):=by
 intro Cr Mk Pu Ou M3
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at cs gd zd ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·try simp only [if_neg (show ¬0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g):=by clear * - g0;omega
  have c21:(0<=(-1)*g):=by clear * - g0;omega
  have c22:(0<=(-1)*w+r+i):=by clear * - wi;omega
  have c23:((0<=w)\/(0<=w+k)):=by clear * - zero;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=r+-2)/\((0<=(-1)*w)/\((0<=w)\/(0<=-1+w+k))))):=by clear * - z3;omega
  have c25:((0<=k+(-1)*r+w+(4)*D)\/(0<=(-1)*k+r+(-1)*w+(4)*D)):=by clear * - zl;omega
  have c26:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c27:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c28:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c29:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c30:(0<=-1+(-26)*i+(3)*b+(16)*v+(-7)*k+(-6)*r+(-4)*e+(8)*w+g+(-4)*(a/2)+(-4)*D+(-80)*(g/16)+(-8)*Cr+(2)*Mk+(-2)*Pu+(-15)*Ou+(-2)*M3):=by clear * - bad;omega
  have c31:(0<=Cr):=by clear * - g0 Cr;unfold Cr e8Cr;split <;> omega
  have c32:(0<=(-1)*Cr):=by clear * - g0 Cr;unfold Cr e8Cr;split <;> omega
  have c33:(0<=Mk):=by clear * - g0 Mk;unfold Mk e8Mk;split <;> omega
  have c34:(0<=(-1)*Mk):=by clear * - g0 Mk;unfold Mk e8Mk;split <;> omega
  have c35:(0<=Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c36:(0<=(-1)*Pu):=by clear * - g0 Pu;unfold Pu e8Pu;split <;> omega
  have c37:(0<=Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c38:(0<=(-1)*Ou):=by clear * - g0 Ou;unfold Ou e8Ou;split <;> omega
  have c39:(0<=M3):=by clear * - g0 M3;unfold M3 e8M3;split <;> omega
  have c40:(0<=(-1)*M3):=by clear * - g0 M3;unfold M3 e8M3;split <;> omega
  exact cutR78x3x0 [((r-e)/2),(a/2),(g/16),(g/8),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=(-1)*g+r):=by clear * - far;omega
  have c26:((0<=(-2)*g+w+r)\/(0<=(-2)*g+i+r)):=by clear * - far;omega
  have c27:((0<=(-5)*g+(4)*r)\/(0<=(-2)*g+w+r)):=by clear * - far;omega
  have c28:((0<=(-1)*w+r+i)\/((0<=w+(-2)*g+(-1)*a+r)/\(0<=(-1)*w+(2)*g+a+(-1)*r))):=by clear * - far;omega
  have c29:(0<=(-1)*w+(2)*r+i):=by clear * - far;omega
  have c30:((((0<=-9+g)\/(0<=7+(-1)*g))\/(0<=7+(-1)*r))\/(0<=(-1)*w+r+4+i)):=by clear * - width;by_contra! neg;have hyp:=width (by omega) (by omega);omega
  have c31:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c32:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c33:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c34:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c35:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c36:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c37:(0<=-1+(-26)*i+(3)*b+(16)*v+(-7)*k+(-6)*r+(-3)*e+(8)*w+g+(-4)*(a/2)+(-4)*D+(-80)*(g/16)+(-8)*Cr+(2)*Mk+(-2)*Pu+(-15)*Ou+(-2)*M3):=by clear * - bad;omega
  have c38:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c39:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c40:(0<=(-1)*Mk+1):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c41:((0<=(-1)*Mk)\/((0<=b+-1)/\(0<=(-1)*b+1))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c42:((0<=(-1)*Mk)\/((0<=k+-6)/\(0<=(-1)*k+6))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c43:((0<=(-1)*Mk)\/((0<=r+-7)/\(0<=(-1)*r+7))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c44:((0<=(-1)*Mk)\/((0<=w+-13)/\(0<=(-1)*w+13))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c45:((0<=(-1)*Mk)\/((0<=g+-8)/\(0<=(-1)*g+8))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c46:((0<=(-1)*Mk)\/((0<=a+-4)/\(0<=(-1)*a+4))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c47:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c48:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c49:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c50:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c51:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c52:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x3x1 [((r-e)/2),(a/2),(g/16),(g/8),(u/2),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=k+(-1)*r+w):=by clear * - near;omega
  have c25:(0<=(-1)*k+r+(-1)*w):=by clear * - near;omega
  have c26:(0<=(-2)*(n/2)+D):=by clear * - near;omega
  have c27:(((0<=-2+v)\/(0<=(-1)*v))\/(0<=r+-2)):=by clear * - near;omega
  have c28:(0<=u):=by clear * - near;omega
  have c29:(0<=(-1)*u):=by clear * - near;omega
  have c30:(0<=-1+n):=by clear * - near;omega
  have c31:((0<=(-1)*a+(-2)*g+w+r+(4)*n)\/(0<=(-2)*g+r+i+(8)*n)):=by clear * - near;omega
  have c32:((0<=(-1)*g)\/(0<=(-1)*i+e)):=by clear * - node;by_contra! neg;have hyp:=node (by omega);omega
  have c33:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c34:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c35:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c36:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c37:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c38:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c39:(0<=-1+(-26)*i+(3)*b+(16)*v+(-7)*k+(-6)*r+(-3)*e+(8)*w+g+(-4)*(a/2)+(-4)*D+(-80)*(g/16)+(-8)*Cr+(2)*Mk+(-2)*Pu+(-15)*Ou+(-2)*M3):=by clear * - bad;omega
  have c40:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c41:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c42:(0<=(-1)*Mk+1):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c43:((0<=(-1)*Mk)\/((0<=b+-1)/\(0<=(-1)*b+1))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c44:((0<=(-1)*Mk)\/((0<=k+-6)/\(0<=(-1)*k+6))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c45:((0<=(-1)*Mk)\/((0<=r+-7)/\(0<=(-1)*r+7))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c46:((0<=(-1)*Mk)\/((0<=w+-13)/\(0<=(-1)*w+13))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c47:((0<=(-1)*Mk)\/((0<=g+-8)/\(0<=(-1)*g+8))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c48:((0<=(-1)*Mk)\/((0<=a+-4)/\(0<=(-1)*a+4))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c49:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c50:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c51:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c52:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c53:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c54:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x3x2 [((r-e)/2),(a/2),(g/16),(g/8),(n/2),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,n,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54⟩
 ·try simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=(4)*u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-4)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=w+(-2)*g+(-1)*a+r):=by clear * - high;omega
  have c26:(0<=(-1)*w+(2)*g+a+(-1)*r):=by clear * - high;omega
  have c27:(0<=(-1)*w+(2)*r+i+(-4)*v):=by clear * - high;omega
  have c28:(0<=(-5)*w+(4)*g+(4)*r+(-2)*e+(5)*i+2):=by clear * - high;omega
  have c29:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - high;omega
  have c30:((((0<=-9+g)\/(0<=7+(-1)*g))\/(0<=7+(-1)*r))\/(0<=(-1)*w+r+4+i)):=by clear * - width;by_contra! neg;have hyp:=width (by omega) (by omega);omega
  have c31:((0<=(-1)*g)\/(0<=(-1)*i+e)):=by clear * - node;by_contra! neg;have hyp:=node (by omega);omega
  have c32:(0<=g+(-16)*(g/16)):=by clear * - gd;omega
  have c33:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c34:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c35:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c36:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c37:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c38:(0<=-1+(-26)*i+(3)*b+(16)*v+(-7)*k+(-6)*r+(-3)*e+(8)*w+g+(-4)*(a/2)+(-4)*D+(-80)*(g/16)+(-8)*Cr+(2)*Mk+(-2)*Pu+(-15)*Ou+(-2)*M3):=by clear * - bad;omega
  have c39:(0<=Cr):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c40:(((0<=(-1)*g)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=(-1)*a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-1+v)\/(0<=-1+(-1)*v))))))\/(0<=Cr+-1)):=by clear * - ge Cr;unfold Cr e8Cr;split <;> omega
  have c41:(0<=(-1)*Mk+1):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c42:((0<=(-1)*Mk)\/((0<=b+-1)/\(0<=(-1)*b+1))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c43:((0<=(-1)*Mk)\/((0<=k+-6)/\(0<=(-1)*k+6))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c44:((0<=(-1)*Mk)\/((0<=r+-7)/\(0<=(-1)*r+7))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c45:((0<=(-1)*Mk)\/((0<=w+-13)/\(0<=(-1)*w+13))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c46:((0<=(-1)*Mk)\/((0<=g+-8)/\(0<=(-1)*g+8))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c47:((0<=(-1)*Mk)\/((0<=a+-4)/\(0<=(-1)*a+4))):=by clear * - ge Mk;unfold Mk e8Mk;split <;> omega
  have c48:(0<=Pu):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c49:((((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+v)\/(0<=-1+(-1)*v))\/(((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-8+r)\/(0<=6+(-1)*r))\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-13+w)\/(0<=11+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-4+a)\/(0<=2+(-1)*a)))))))))\/(0<=Pu+-1)):=by clear * - ge Pu;unfold Pu e8Pu;split <;> omega
  have c50:(0<=Ou):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c51:((((0<=-8+k)\/(0<=6+(-1)*k))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-2+a)\/(0<=(-1)*a))))))\/(0<=Ou+-1)):=by clear * - ge Ou;unfold Ou e8Ou;split <;> omega
  have c52:(0<=M3):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  have c53:((((0<=-2+b)\/(0<=(-1)*b))\/(((0<=-7+k)\/(0<=5+(-1)*k))\/(((0<=-6+r)\/(0<=4+(-1)*r))\/(((0<=-12+w)\/(0<=10+(-1)*w))\/(((0<=-9+g)\/(0<=7+(-1)*g))\/((0<=-1+a)\/(0<=-1+(-1)*a)))))))\/(0<=M3+-1)):=by clear * - ge M3;unfold M3 e8M3;split <;> omega
  exact cutR78x3x3 [((r-e)/2),(a/2),(g/16),(g/8),(u/2),(z/8),Cr,D,M3,Mk,Ou,Pu,a,b,e,g,i,k,r,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53⟩
end ProximityPrize.SubmissionBinaryLower.ScoutE8Rates78
namespace ProximityPrize.SubmissionBinaryLower.ScoutE8Rates78
open T60
set_option maxHeartbeats 4000000
theorem markSum {i b v k r e w g a z u n D:ℤ}
  (ft:EFrame false 3 2 i b v k r e w g a z u n D) :
  e8M3 b k r w g a + e8Mk b k r w g a<=b:=by
 have bn:=ft.st.bn
 clear * - bn
 unfold e8M3 e8Mk
 split_ifs <;> omega
theorem collect78 {L:Type*} (S:Finset L) {i b v k t e f g a z u n D c:L→ℤ}
 (hp:∀ x,EFrame false 3 2 (i x) (b x) (v x) (k x) (2*t x+e x) (e x) (g x-f x) (g x) (a x) (z x) (u x) (n x) (D x))
 (eq:∀ x,c x=g x-g x%16)
 (shift:∀ x,a x+2*g x-2*(g x-f x)<=k x\/2*t x+e x-2*(g x-f x)<=2*k x)
 (three:∀ x,g x=0->v x=1->k x=1-2*(g x-f x)\/2+(2*t x+e x)-2*(g x-f x)<=2*k x)
 (small:∀ x,g x=0->2*t x+e x=1->g x-f x=1->False)
 (width:∀ x,g x=8->8<=2*t x+e x->g x-f x<=2*t x+e x+4+i x)
 (src:∀ x,g x=0->e x=1->i x+v x=0)
 (node:∀ x,0<g x->i x<=e x)
 (wGuard:∀ x,2*(g x-f x)<=2*t x+e x+2*i x\/g x-f x+e x<=2*t x+e x+g x+i x)
 (g0:∀ x,g x=0->g x-f x<=0\/1<=i x\/2<=a x) :
 let j8:=∑ x∈S,e8J8 (e x) (g x)
 let cr:=∑ x∈S,e8Cr (i x) (v x) (e x) (g x) (a x)
 let mk:=∑ x∈S,e8Mk (b x) (k x) (2*t x+e x) (g x-f x) (g x) (a x)
 let pu:=∑ x∈S,e8Pu (i x) (v x) (k x) (2*t x+e x) (e x) (g x-f x) (g x) (a x)
 let ou:=∑ x∈S,e8Ou (k x) (2*t x+e x) (e x) (g x) (a x)
 let m3:=∑ x∈S,e8M3 (b x) (k x) (2*t x+e x) (g x-f x) (g x) (a x)
 m3+mk<=∑ x∈S,b x /\
 4*(∑ x∈S,v x)-3*(∑ x∈S,i x)+(∑ x∈S,b x)+mk+2*pu+3*ou+3*m3<=2*(∑ x∈S,k x)-((∑ x∈S,g x)-(∑ x∈S,f x)) /\
0<=(8)*((∑ x∈S,i x))+(-4)*((∑ x∈S,b x))+(-7)*((∑ x∈S,v x))+(3)*((∑ x∈S,k x))+(2)*(2*(∑ x∈S,t x)+(∑ x∈S,e x))+(-3)*((∑ x∈S,e x))+(-2)*((∑ x∈S,g x)-(∑ x∈S,f x))+(-1)*((∑ x∈S,g x))+(1)*(4*(∑ x∈S,D x))+(1)*((∑ x∈S,c x))+(2)*(j8)+(3)*(mk)+(2)*(pu)+(1)*(ou)+(3)*(m3) /\
 0<=(22)*((∑ x∈S,i x))+(-4)*((∑ x∈S,b x))+(-1)*((∑ x∈S,v x))+(4)*((∑ x∈S,k x))+(4)*(2*(∑ x∈S,t x)+(∑ x∈S,e x))+(-7)*((∑ x∈S,e x))+(-3)*((∑ x∈S,g x)-(∑ x∈S,f x))+(-2)*((∑ x∈S,g x))+(2)*(4*(∑ x∈S,D x))+(1)*((∑ x∈S,c x))+(1)*(j8)+(4)*(cr)+(1)*(mk)+(6)*(pu)+(5)*(ou)+(1)*(m3) /\
 0<=(7)*((∑ x∈S,i x))+(-2)*((∑ x∈S,b x))+(-5)*((∑ x∈S,v x))+(2)*((∑ x∈S,k x))+(1)*(2*(∑ x∈S,t x)+(∑ x∈S,e x))+(-2)*((∑ x∈S,g x)-(∑ x∈S,f x))+(1)*((∑ x∈S,a x)-(∑ x∈S,a x%2))+(1)*((∑ x∈S,c x))+(3)*(cr)+(-1)*(pu)+(2)*(ou) /\
 0<=(26)*((∑ x∈S,i x))+(-3)*((∑ x∈S,b x))+(-16)*((∑ x∈S,v x))+(7)*((∑ x∈S,k x))+(6)*(2*(∑ x∈S,t x)+(∑ x∈S,e x))+(4)*((∑ x∈S,e x))+(-8)*((∑ x∈S,g x)-(∑ x∈S,f x))+(-1)*((∑ x∈S,g x))+(2)*((∑ x∈S,a x)-(∑ x∈S,a x%2))+(1)*(4*(∑ x∈S,D x))+(5)*((∑ x∈S,c x))+(-1)*(j8)+(8)*(cr)+(-2)*(mk)+(2)*(pu)+(15)*(ou)+(2)*(m3) /\
 0<=(112)*((∑ x∈S,i x))+(-112)*((∑ x∈S,b x))+(-224)*((∑ x∈S,v x))+(66)*((∑ x∈S,k x))+(46)*(2*(∑ x∈S,t x)+(∑ x∈S,e x))+(-112)*((∑ x∈S,e x))+(-46)*((∑ x∈S,g x)-(∑ x∈S,f x))+(-22)*((∑ x∈S,g x))+(22)*(4*(∑ x∈S,D x))+(13)*((∑ x∈S,c x))+(144)*(j8)+(-48)*(cr)+(112)*(mk)+(48)*(pu)+(32)*(ou)+(112)*(m3):=by
 dsimp only
 have ie (x:L) (h:g x=0):i x+e x<=1:=by
  have he:=(hp x).st.eu
  have hi:=(hp x).st.iv
  have hv:=(hp x).st.vn
  have hs:=src x h
  clear * - he hi hv hs
  omega
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=S) (fun x _=>markSum (hp x))
 ·simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] using
   Finset.sum_le_sum (s:=S) (fun x _=>(e8SiteBudget_m3 (hp x)).2.2.2.2.2)
 ·have pay:=Finset.sum_le_sum (s:=S) (fun x _=>liteRate78x0 (hp x) (width x) (node x) (src x))
  simp only [e8J8,<-eq,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at pay
  try simp only [e8J8]
  convert pay using 1 <;> ring
 ·have pay:=Finset.sum_le_sum (s:=S) (fun x _=>liteRate78x1 (hp x) (width x) (node x) (src x))
  simp only [e8J8,<-eq,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at pay
  try simp only [e8J8]
  convert pay using 1 <;> ring
 ·have pay:=Finset.sum_le_sum (s:=S) (fun x _=>liteRate78x2 (hp x) (width x) (node x) (src x))
  simp only [e8J8,<-eq,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at pay
  try simp only [e8J8]
  convert pay using 1 <;> ring
 ·have pay:=Finset.sum_le_sum (s:=S) (fun x _=>liteRate78x3 (hp x) (width x) (node x) (src x))
  simp only [e8J8,<-eq,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at pay
  try simp only [e8J8]
  convert pay using 1 <;> ring
 ·have pay:=Finset.sum_le_sum (s:=S) (fun x _=>scout_e8_rate1 (hp x) (shift x) (three x) (fun h=>small x h.1 h.2.1 h.2.2) (width x) (ie x) (node x) (wGuard x) (g0 x))
  simp only [e8J8,<-eq,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at pay
  try simp only [e8J8]
  convert pay using 1 <;> ring
end ProximityPrize.SubmissionBinaryLower.ScoutE8Rates78
