import ProximityPrize.SubmissionBinaryLower.Fork53
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem Frame53.neg {k r e w a H c b v i p T u z L xT:ℤ}
    (h:Frame53 k r e w a H 0 c b v i p T u z L xT) (hz:Zero53 k r e w v i):
    0≤w∨w≤ -1∧v≤k+w:=by
 by_cases hw:w<0
 · have vi:=h.q.hi
   have vv:=h.q.hv
   have n:=hz.neg hw
   by_cases hv:v=1
   · have :=(hz.hv hv).2.2.2 hw;omega
   omega
 omega
theorem rateA128_0x53:Rules53 .a 128 ⟨2085093439,1251714664,-1180657238,444277021,537459039,-495875492,-55707155,0,332202997,39773964,5259100,94630879,-510882500,159457589,28059764,0,26576240⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,h.cz,ezr,erz,kwz,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,ezr,erz,kwz,l,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,erz,az,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,un,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,ur,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hr,h.q.he.1,ut,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.so,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,ezr,erz,kz,t,qz,y]
    · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,kz,t,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s2]
          · obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
            rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
            · rcases h.neg hz with s4|⟨s4,s41⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s25,s26,s4]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s25,s26,s41]
            · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s21,s25,s26,s3]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
          · rcases h.neg hz with s3|⟨s3,s31⟩
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s3,s45,s46]
            · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1,s3,s31]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s2,s31,s35,s36]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
          · rcases h.neg hz with s3|⟨s3,s31⟩
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s3,s45,s46]
            · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1,s3,s31]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s2,s31,s35,s36]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s2]
          · obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
            linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,kz,kwz,t,y,s01,s1,s21]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s2]
          · obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
            linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,t,y,s01,s1,s21]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
          · rcases h.neg hz with s3|⟨s3,s31⟩
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s3,s45,s46]
            · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1,s3,s31]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s2,s31,s35,s36]
      · rcases h.fix with s1|⟨s1,s11,s12⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,av,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s0,s01,s1]
        · rcases splitGap53 h.q.hp (by decide) (15) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s0,s11,s2]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s01,s11,s2]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
          · rcases h.neg hz with s3|⟨s3,s31⟩
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s3,s45,s46]
            · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1,s3,s31]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kwz,t,y,s1,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,t,y,s1,s2,s31,s35,s36]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,ezr,kz,kwz,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,h.q.hL,ef,her,lf,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,t,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,ef,gr,her,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,lmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,l,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hk,rv,l,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,rb,h.cz,hk,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hL,g,y,s0,s1,s21]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.cz,hk,rv,y,s0,s1,s2,s21,s3]
            · have s36:1≤e:=by have:=h.q.hi;omega
              have s37:=hv s3
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.cz,hk,rv,y,s1,s11,s2,s21,s37]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hL,y,s0,s1,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y]
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,lb,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s1]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,h.q.hc,cm,h.cz,high.w2,high.w5,lm,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
            · rcases step53 p (333) with s3|s3
              · linarith only [lev,h.bi,h.q.he.2,ut,av,cm,h.cz,high.eq,high.w2,lm,g,y,t,l,s0,s01,s2,s3]
              · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,h.q.hc,h.cz,hg,high.eq,high.w2,lm,y,t,l,s01,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,uk,ur,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,lb,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,uk,ue,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,ue,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateE128_0x53:EvenRules53 128 ⟨2192372159,1219824145,-1269320163,582142924,473398132,-782019350,-610158686,0,356336023,1161471140,5303556,29349529,150,0,0,0,0⟩:=by
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
    rcases cost with t|t|t
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,rb,hg,ie,hw]
  · intro k r e w a H G c b v i p T u h lev hb0 high
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
    · rcases splitGap53 h.q.hp (by decide) (51) with s1|s1
      · rcases step53 e 0 with s2|s2
        · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,ie,high.eq,la,s0,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,lm,la,s0,s2]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,cm,high.eq,s0,s1,s2]
        · rcases step53 a (2) with s3|s3
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,cm,high.eq,s0,s1,s3]
          · rcases splitGap53 h.q.hp (by decide) (52) with s4|s4
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,s0,s3,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,s0,s4]
    · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,lm,s0,s11,s2,s3]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.so,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,s0,s11,s2,s31,s36]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,lb,s0,s11,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,lb,s0,s11,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,cm,high.w5,lm,la,lb,s0,s11,s21]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,lm,s0,s11,s2,s3]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.so,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,s0,s11,s2,s31,s36]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,s0,s11,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,s0,s11,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,cm,high.w5,lm,la,s0,s11,s21]
      · rcases h.fix with s2|⟨s2,s21,s22⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,un,cm,high.w2,high.w5,lm,la,s0,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (43) with s3|s3
          · rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
            · linarith only [lev,h.q.hi,h.bi,un,cm,h.pay.floor,ie,high.eq,high.w5,lm,s0,s11,s21,s3,s4]
            · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s1,s41]
            · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s1,s41]
            · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,cm,high.w2,high.w5,lm,la,lb,s1,s41]
          · rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
            · linarith only [lev,h.q.hi,h.bi,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s0,s11,s21,s3,s4]
            · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s1,s41]
            · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s1,s41]
            · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,cm,high.w2,high.w5,lm,la,lb,s1,s41]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · linarith only [lev,h.bi,h.q.hv.2,h.so,h.pay.pole.1,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s0,s11,s2]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,cm,high.w2,high.w5,lm,la,lb,s21]

theorem rateE128_1x53:EvenRules53 128 ⟨2909306177,1744409073,-1634931580,737335688,622643580,-1126827830,-778301605,19541303,199178329,0,5329838,361349759,610816,0,0,0,0⟩:=by
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
    rcases cost with t|t|t
    · rcases step53 e 0 with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,erz,s0]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,erz,az,t,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,erz,az,t]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,erz,az,t]
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
    · rcases step53 w (-1) with s1|s1
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s2|s2
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,hw,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,s1,s2]
      · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
        · rcases step53 w (0) with s3|s3
          · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s4|s4
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,hw,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,s2,s3,s4]
          · rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
            · rcases step53 i 0 with s5|s5
              · linarith only [lev,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,s0,s3,s4,s5]
              · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,hw,s0,s5]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,s0,s4]
        · have s26:1≤e:=by have:=h.q.hi;omega
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,s0,s1,s23]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,hw,s0]
  · intro k r e w a H G c b v i p T u h lev hb0 high
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,lm,la,s1]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,un,yn,cm,high.eq,high.w2,high.w5,s01,s1,s2,s3]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,un,ay,cm,high.eq,high.w2,high.w5,s01,s1,s2,s3,s31]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,lb,s01,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ay,h.q.hc,cm,h.pay.floor,high.w5,lm,la,s01,s1,s21]
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,lm,la,s1]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pole.1,un,yn,ay,cm,high.eq,high.w5,lm,s01,s1,s2,s3]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,un,ay,cm,high.eq,high.w2,high.w5,s01,s1,s2,s3,s31]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ay,h.q.hc,high.w2,high.w5,lm,la,lb,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ay,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s21]
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,un,ay,h.q.hc,hg,high.eq,lm,la,s0,s1]
      · rcases h.fix with s2|⟨s2,s21,s22⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,un,ay,cm,high.w5,lm,la,s0,s01,s1,s2]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
          · rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
            · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,un,ay,cm,high.w2,high.w5,la,s0,s01,s1,s21,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ay,h.q.hc,high.w5,lm,la,lb,s0,s01,s1,s41]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ay,h.pay.floor,high.w5,lm,la,lb,s0,s01,s1,s41]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ay,h.q.hc,cm,h.pay.floor,high.w5,lm,la,s0,s01,s1,s41]
          · rcases splitGap53 h.modT (by decide) (9) with s4|s4
            · rcases h.bucket hg with s5|⟨s5,s51⟩|⟨s5,s51⟩|⟨s5,s51⟩
              · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,un,ay,cm,high.w2,high.w5,la,s0,s01,s1,s21,s5]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ay,h.q.hc,high.w5,lm,la,lb,s0,s01,s1,s51]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ay,h.pay.floor,high.w5,lm,la,lb,s0,s01,s1,s51]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ay,h.q.hc,cm,h.pay.floor,high.w5,lm,la,s0,s01,s1,s51]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,un,ya,cm,high.eq,high.w5,lm,s1,s21,s3,s4]
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,lm,la,s1]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,un,ay,cm,h.pay.floor,high.eq,high.w2,high.w5,s01,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,lb,s01,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ay,h.q.hc,cm,h.pay.floor,high.w5,lm,la,s01,s1,s21]

theorem rateF128_0x53:Rules53 .f 128 ⟨2069327552,1236537097,-1166670089,395786405,574300722,-390418128,-133341019,0,187553237,22455354,5260356,41350709,-426472632,150,28471014,0,10419625⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,ezr,erz,kwz,l,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,erz,az,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,ur,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,ur,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s01]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s2]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
              · rcases h.neg hz with s5|⟨s5,s51⟩
                · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s1,s35,s36,s5]
                · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,y,s1,s35,s36,s51]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s1,s31,s35,s36,s4]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
            · rcases h.neg hz with s4|⟨s4,s41⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0,s1,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,y,s0,s1,s2,s41]
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s1,s3,s41,s45,s46]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,az,y,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
            · rcases h.neg hz with s4|⟨s4,s41⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0,s1,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,y,s0,s1,s2,s41]
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s1,s3,s41,s45,s46]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s2]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s1,s31,s36]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s2]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s3]
            · obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s1,s31,s36]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,az,y,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
            · rcases h.neg hz with s4|⟨s4,s41⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0,s1,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,y,s0,s1,s2,s41]
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s1,s3,s41,s45,s46]
      · rcases h.fix with s1|⟨s1,s11,s12⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,uv,av,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s0,s01,s1]
        · rcases splitGap53 h.q.hp (by decide) (15) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.pay.pos,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s11,s2]
          · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s3|s3
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,az,y,s01,s3]
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s01,s11,s2,s3]
      · rcases splitGap53 h.q.hp (by decide) (15) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s1]
        · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s2|s2
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s01,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
            · rcases h.neg hz with s4|⟨s4,s41⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0,s1,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,kz,y,s0,s1,s2,s41]
            · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1,s2,s4]
              · obtain ⟨s46,s47,s48,_⟩:=hz.hv s4
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s1,s3,s41,s45,s46]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,y,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,av,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,gr,her,t,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,ef,gr,her,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,a1,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases h.fix with s2|⟨s2,s21,s22⟩
            · rcases splitGap53 h.q.hp (by decide) (31) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,hk,lmu,t,y,s0,s1,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,ie,hk,lmu,t,y,s0,s1,s2,s3]
            · rcases splitGap53 h.q.hp (by decide) (31) with s3|s3
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s4|s4
                · rcases step53 w (42) with s5|s5
                  · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,uv,h.q.hc,h.cz,hg,hk,lmu,t,y,s0,s1,s2,s3,s5]
                  · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hk,hs,lmu,t,y,s0,s3,s5]
                · rcases step53 w (42) with s5|s5
                  · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,uv,h.q.hc,h.cz,hg,hk,lmu,t,y,s0,s1,s2,s3,s5]
                  · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hk,hs,lmu,t,y,s0,s3,s5]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
                · rcases step53 w (42) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,h.q.hc,h.cz,ie,hk,lmu,t,y,s0,s1,s2,s3,s5]
                  · rcases step53 e 0 with s6|s6
                    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ut,cm,h.cz,hs,lmu,t,y,s0,s3,s5,s6]
                    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,h.cz,lmu,t,y,g,s0,s2,s3,s5,s6]
                · rcases splitGap53 h.modT (by decide) (0) with s5|s5
                  · rcases step53 w (42) with s6|s6
                    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,ya,h.q.hc,h.cz,ie,hk,lmu,t,y,s0,s22,s3,s4,s6]
                    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ya,cm,h.cz,hs,l,y,g,s22,s3,s4,s5,s6]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,ya,h.q.hc,h.cz,ie,hk,lmu,t,y,s0,s1,s22,s3,s4,s5]
          · have s16:1≤e:=by have:=h.q.hi;omega
            have s17:=hv s1
            rcases splitGap53 h.q.hp (by decide) (31) with s2|s2
            · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,hg,hk,lmu,t,y,s0,s13,s2]
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,ie,hk,lmu,l,y,g,s0,s16,s2]
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ur,ue,cm,h.cz,hk,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,uv,ue,cm,h.pay.floor,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,cm,h.pay.floor,rb,h.cz,hk,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,h.pay.floor,rb,h.cz,hk,rv,hL,g,y,s0,s1,s21]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.cz,hk,rv,y,s0,s1,s11,s2,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,cm,h.pay.floor,rb,h.cz,hk,rv,hL,y,s0,s1,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,ut,uv,av,uk,ur,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,um,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s1,s21,s26]
        · rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s1,s21,s26]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (57) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s0,s01,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
        · rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s1,s21,s26]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s01,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (44) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s01,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,h.q.hc,cm,h.cz,high.w2,high.w5,lm,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
            · rcases step53 p (333) with s3|s3
              · linarith only [lev,h.bi,h.q.he.2,ut,av,cm,h.cz,high.eq,high.w2,lm,g,y,t,l,s0,s01,s2,s3]
              · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,h.q.hc,h.cz,hg,high.eq,high.w2,lm,y,t,l,s01,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.fix with s1|⟨s1,s11,s12⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,av,cm,h.pay.floor,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s11]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.so,uv,ur,ue,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,ut,uv,uk,ur,ue,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,uv,uk,ur,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateG128_0x53:Rules53 .g 128 ⟨2024179120,917700063,-1132621171,371695222,570036286,-840468933,-237118918,0,24213590,1031359046,5215385,74676388,-307079392,26838108,30138412,2794443,19793619⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hK,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,erz,kwz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
        · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
          · rcases step53 e 0 with s3|s3
            · linarith only [lev,h.bi,h.pay.pole.1,ut,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2,s3]
            · rcases step53 p (519) with s4|s4
              · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2,s4]
              · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s3,s4]
          · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,ut,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ut,uk,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ef,gr,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,hw,ef,gr,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,g,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,lb,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (57) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s22]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s3]
              · rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,ie,high.eq,la,y,t,x,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s3]
              · rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s01,s1,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s01,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s1]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases splitGap53 h.modT (by decide) (0) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s1,s2,s4]
                · rcases step53 a (0) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s2,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s4,s5]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s22]
        · rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s3]
              · rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,x,s01,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (42) with s1|s1
          · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,ut,ay,cm,h.cz,h.q.hX,ie,high.eq,lm,g,y,t,l,s0,s01,s1,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,ut,ya,cm,h.cz,h.q.hX,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s2,s3]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2,s25,s26]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 p (333) with s2|s2
            · linarith only [lev,h.bi,h.q.hv.2,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s1,s2]
            · rcases step53 e 0 with s3|s3
              · rcases splitGap53 h.q.hp (by decide) (42) with s4|s4
                · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s2,s3,s4]
                · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,ut,ay,cm,h.cz,h.q.hX,ie,high.eq,lm,g,y,t,l,s0,s01,s1,s4,s5]
                  · rcases splitGap53 h.q.hp (by decide) (43) with s6|s6
                    · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hX,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s5,s6]
                    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s6]
              · rcases step53 i 0 with s4|s4
                · linarith only [lev,h.bi,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1,s3,s4]
                · linarith only [lev,h.bi,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s2,s3,s4]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15,s16]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.pay.pos,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.cz,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
      · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
        · linarith only [lev,h.bi,h.q.he.1,ut,av,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,g,cg,y,s0,s11]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,high.eq,high.w2,lm,la,cg,y,s0,s02,s03]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]

theorem rateG128_1x53:Rules53 .g 128 ⟨2061841860,1030921680,-1164979561,386871212,581819473,-968690385,-240987809,0,19512327,0,5220818,111141778,-311161270,150,30181957,3639084,20116651⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s11]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
          · rcases step53 p (519) with s3|s3
            · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s3]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,ef,her,lf,t,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,z2,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hs,lmu,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,hL,lmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · rcases h.fix with s1|⟨s1,s11,s12⟩
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s2|s2
            · rcases step53 w (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,l,x,y,g,s0,s3]
              · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,cm,h.cz,hk,hs,l,x,y,g,s1,s3]
            · rcases step53 w (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s2,s3]
              · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,cm,h.cz,hk,hs,l,x,y,g,s1,s3]
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,un,ue,cm,h.cz,hs,l,x,y,g,s0,s1,s12]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hs,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (57) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.eq,la,g,y,t,s0,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,h.q.hX,high.eq,la,g,y,t,s0,s11]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s0|s0
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · rcases splitGap53 h.q.hp (by decide) (44) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,ay,h.q.hc,h.pay.floor,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s2]
          · rcases splitGap53 h.q.hp (by decide) (44) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,ay,h.q.hc,h.pay.floor,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s2]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,ay,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s22]
          · rcases splitGap53 h.q.hp (by decide) (44) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,ay,h.q.hc,h.pay.floor,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · rcases splitGap53 h.q.hp (by decide) (50) with s1|s1
          · rcases step53 p (333) with s2|s2
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,lm,g,y,t,l,s0,s01,s2,s3]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2,s3,s31,s35]
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · rcases step53 i 0 with s4|s4
                · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,lm,g,y,t,l,s01,s3,s4]
                · linarith only [lev,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s2,s4]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s3,s31,s35]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s0,s02]
      · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s11]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s1,s11]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,g,cg,y,s0,s11]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.cz,lm,la,g,cg,y,s01,s1,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y]

theorem rateP128_0x53:Rules53 .p 128 ⟨2022193747,850143970,-1128888412,409866178,528736071,-790455263,-299977050,0,60008243,1060733462,5231680,36782722,-242041502,204146854,7119993,21911449,24637890⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hK,re,h.so,h.pay.pos,h.pay.pole.1,uk,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,ez,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,h.q.hL,h.q.hX,ez,erz,kwz,qz,y]
    · linarith only [lev,h.bi,re,h.pay.pos,um,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,h.q.hL,h.q.hX,ez,erz,kwz,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,lf,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ef,gr,j,y]
    · rcases hf with s0|s0
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hX,hg,ie,ef,her,lf,l,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hX,ie,ef,gr,her,l,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,ef,gr,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,hX,lmu,xmu,y,g,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · rcases splitGap53 h.q.hp (by decide) (51) with s0|s0
        · rcases step53 e 0 with s1|s1
          · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,ie,high.eq,la,y,t,l,x,s0,s1]
          · rcases h.m54 high with ⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1,s2]
            · rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s1,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1,s32]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,la,g,y,t,l,x,s0]
      · rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s3]
              · rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s3]
              · rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases splitGap53 h.modT (by decide) (0) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s1,s2,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s1,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s3]
              · rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
              · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01,s2]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s01,s2,s3]
                · rcases splitGap53 h.q.hp (by decide) (43) with s4|s4
                  · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w5,lm,g,y7,eq7,s0,s01,s1,s3,s4]
                  · linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,g,y7,eq7,s0,s01,s1,s4]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s15,s16]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
              · rcases step53 p (973) with s3|s3
                · linarith only [lev,h.bi,h.q.hv.2,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s01,s2,s3]
                · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s2,s3]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s01,s2,s3]
                · rcases splitGap53 h.q.hp (by decide) (43) with s4|s4
                  · rcases step53 e 0 with s5|s5
                    · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s01,s1,s3,s4,s5]
                    · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1,s2,s5]
                  · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1,s4]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15,s16]
          · rcases h.fix with s1|⟨s1,s11,s12⟩
            · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01,s1]
            · rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
              · linarith only [lev,h.bi,h.q.ha,h.q.he.1,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01,s2]
              · rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
                · linarith only [lev,h.q.hi,h.bi,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,g,y7,eq7,s01,s11,s2,s3]
                · linarith only [lev,h.q.hi,h.bi,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w5,lm,g,y7,eq7,s01,s11,s32]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s02]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,high.eq,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]

theorem rateP128_1x53:Rules53 .p 128 ⟨2018055242,840880110,-1125431857,410660078,525063535,-935723312,-290306133,0,61181145,0,5230271,35351231,-242863463,18145871,9097082,19463516,25289268⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,ezr,erz,t,l,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,ez,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,ez,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hX,ef,gr,her,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,av,ue,h.q.hc,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,lmu,xmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y]
