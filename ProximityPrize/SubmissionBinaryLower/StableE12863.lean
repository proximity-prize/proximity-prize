import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2278871317 (.sub (.v 0) (.v 1))) (.mul 1039323764 (.v 1))) (.mul (-1175189937) (.v 2))) (.mul 543944485 (.v 3))) (.mul 415837544 (.sub (.v 4) (.v 5)))) (.mul (-959781429) (.v 6))) (.mul (-547214650) (.sub (.v 7) (.v 5)))) (.mul 92465117 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 134647870 (.v 11))) (.mul 20000000500 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr6:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr17:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr18:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr19:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr21:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr22:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr24:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr25:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr26:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr30:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.k 128) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr32:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr33:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2278871317 (.sub (.v 0) (.v 1))) (.mul 1039323764 (.v 1))) (.mul (-1175189937) (.v 2))) (.mul 543944485 (.v 3))) (.mul 415837544 (.sub (.v 4) (.v 5)))) (.mul (-959781429) (.v 6))) (.mul (-547214650) (.sub (.v 7) (.v 5)))) (.mul 92465117 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 134647870 (.v 11))) (.mul 515896669 (.v 6))) (.mul 20000000500 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr35:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fr36:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.neg (.k 1)))
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr40:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr42:FQ.R:=.le (.mul 128 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr43:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr44:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 0))
private noncomputable def fr45:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr46:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr47:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr48:FQ.R:=.le (.mul 128 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr49:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr50:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr51:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr52:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr54:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr57:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr58:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr60:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr61:FQ.R:=.le (.mul 128 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr62:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr63:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr64:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr65:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr66:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr67:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr68:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr69:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr70:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 42))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 2))
private noncomputable def fr72:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 11)
private noncomputable def fr73:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr74:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr75:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr76:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr77:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 2))
private noncomputable def fr79:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr80:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr82:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fr83:FQ.R:=.eq (.v 12) (.mul 2 (.k 128))
private noncomputable def fr84:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr87:FQ.R:=.eq (.v 12) (.mul 3 (.k 128))
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr89:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr91:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr92:FQ.R:=.eq (.v 5) (.mul 3 (.k 128))
private noncomputable def fr93:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 127))
private noncomputable def fr94:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr95:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr96:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr97:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr98:FQ.R:=.eq (.v 6) (.mul 3 (.k 128))
private noncomputable def fr99:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr100:FQ.R:=.le (.v 2) (.k 256)
private noncomputable def fr101:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr102:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr103:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 7))
private noncomputable def fr105:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fr106:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr107:FQ.R:=.le (.mul 128 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr109:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fr110:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr112:FQ.R:=.eq (.v 8) (.k 1)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr13,fr37,fr100,fr99,fr101],[2,1,3,1,3]⟩]
private theorem frk0:FQ.allOk 4 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr21,fr22,fr23,fr24,fr25],[1,2,2,1,1]⟩,⟨[fr27,fr46,fr47,fr36,fr48],[2,2,2,2,1]⟩,⟨[fr27,fr46,fr47,fr51,fr48],[2,2,2,2,1]⟩,⟨[fr46,fr47,fr51,fr58,fr48],[2,2,2,(-2),1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr52,fr27,fr46,fr90,fr91,fr92,fr93],[5,3,3,3,1,(-4),6]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr52,fr15,fr95,fr96,fr97,fr98,fr99,fr93],[80,24,7,(-3),3,(-34),12,51]⟩,⟨[fr27,fr46,fr102,fr95,fr96,fr98,fr100,fr103],[6,1,5,2,3,(-2),3,3]⟩]
private theorem frk3:FQ.allOk 7 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr65,fr2,fr30,fr66,fr27,fr67,fr68,fr69,fr70,fr71],[5,7,3,3,1,1,6,(-3),5,1]⟩]
private theorem frk4:FQ.allOk 9 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[2,269295740,1557861670,2444537792,34557314,44055221,140875013,69113428,53553128,1796896302,140875013,(-1018774342),40369861468]⟩,⟨[fr0,fr1,fr13,fr2,fr3,fr14,fr15,fr5,fr8,fr16,fr11,fr17],[1,134647870,1039323164,744372921,1239547553,20184930734,1866009730,92465117,959781429,600,(-543943885),1091159135]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr14,fr18,fr6,fr7,fr9,fr11,fr19,fr20],[2,269295740,1884455474,2373706007,105389099,40316308340,53553128,184930234,25846764,1893716094,(-1062041006),184930234,212495355]⟩,⟨[fr0,fr1,fr26,fr2,fr27,fr3,fr4,fr14,fr18,fr6,fr10,fr11,fr28],[3,403943610,1812456002,99345793,750722788,3563136546,906228901,60474462510,80329692,277395351,277395351,180624347,1066888285]⟩,⟨[fr0,fr1,fr29,fr2,fr30,fr3,fr15,fr18,fr5,fr6,fr9,fr10,fr31],[2,269295740,1200,1592418984,103670742,2479095106,80632616680,40369861468,53553128,131377106,1919564058,131377106,543944485]⟩,⟨[fr0,fr1,fr26,fr2,fr27,fr3,fr4,fr15,fr18,fr5,fr16,fr32],[3,403943610,2879344287,839066729,238625205,2866108729,1091159135,120948925020,60554792202,277395351,697027817,623756316]⟩]
private theorem frk5:FQ.allOk 12 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr33,fr1,fr26,fr13,fr34,fr4,fr15,fr18,fr5,fr35,fr36,fr37,fr38],[1,134647870,443884760,1187712182,697027817,131377106,40316308340,20184930734,92465117,50,649681513,1108170447,207918772]⟩,⟨[fr33,fr1,fr2,fr39,fr4,fr15,fr18,fr40,fr5,fr35,fr41,fr37,fr42],[6,807887220,5881537490,218401918,3233169278,244561158600,121109584404,2663308560,554790702,300,4462964532,4204116040,193342607]⟩,⟨[fr33,fr1,fr26,fr2,fr3,fr4,fr43,fr15,fr18,fr5,fr35,fr44,fr45],[6,807887220,1269252926,1678133458,7126273092,2182318270,1394055634,241897850040,121109584404,554790702,300,550484815,1871306044]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr15,fr18,fr5,fr35,fr36,fr49,fr50,fr44],[1,134647870,575261866,1039323764,1239547553,40316308340,20184930734,92465117,50,1175189937,1091159135,131377106,273607325]⟩,⟨[fr33,fr1,fr26,fr2,fr30,fr3,fr4,fr15,fr18,fr5,fr35,fr28,fr52],[1,134647870,28047216,1068774199,55105536,692332903,547214650,40316308340,20184930734,92465117,50,415837544,550484815]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr4,fr15,fr18,fr5,fr35,fr53,fr36,fr54],[1,134647870,443884760,360732008,1108170447,131377106,40316308340,20184930734,92465117,50,415837544,649681513,281190273]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr4,fr14,fr5,fr35,fr55,fr56,fr57,fr44],[6,807887220,2663308560,1871306044,5254967048,2182318270,121109584404,554790702,300,(-1678133458),1394055634,321318768,550484815]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr15,fr18,fr59,fr5,fr35,fr60,fr50,fr44],[1,134647870,575261866,1039323764,1239547553,41491498277,20184930734,1175189937,92465117,50,1091159135,131377106,273607325]⟩,⟨[fr33,fr1,fr26,fr30,fr3,fr15,fr18,fr59,fr5,fr35,fr53,fr50,fr61],[2,269295740,1150523732,103670742,2479095106,82879325812,40369861468,2246709132,184930234,100,2182318270,262754212,543944485]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr4,fr15,fr18,fr5,fr35,fr53,fr60,fr36],[1,134647870,443884760,360732008,1108170447,131377106,40316308340,20184930734,92465117,50,415837544,281190273,649681513]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr14,fr5,fr35,fr28,fr62,fr55,fr63,fr57],[1,134647870,28047216,1039323764,1239547553,20184930734,92465117,50,415837544,550484815,1175189937,547214650,53553128]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr4,fr15,fr18,fr59,fr5,fr35,fr53,fr64],[1,134647870,443884760,360732008,1108170447,131377106,40965989853,20184930734,649681513,92465117,50,415837544,281190273]⟩,⟨[fr33,fr26,fr2,fr30,fr3,fr15,fr18,fr5,fr72,fr35,fr73,fr74,fr75],[2,3332842002,6482563948,103670742,2479095106,80632616680,40369861468,184930234,269295740,269295840,2182318270,2445072482,543944485]⟩,⟨[fr33,fr1,fr26,fr13,fr2,fr3,fr4,fr15,fr18,fr5,fr35,fr76,fr77,fr78],[10,1346478700,3044791966,2189472984,4655629942,6899537568,2707826694,403163083400,201849307340,924651170,2788111768,1394055634,(-1394055634),1382159903]⟩,⟨[fr33,fr1,fr13,fr3,fr15,fr18,fr6,fr79,fr77,fr80,fr36,fr81,fr82,fr75],[2,269295740,81259492,2479095106,80632616680,40369861468,184930234,522211947,1751566075,86150439,2350379874,193256695,1758886018,543944485]⟩,⟨[fr33,fr26,fr13,fr3,fr4,fr15,fr18,fr5,fr79,fr76,fr77,fr36,fr83,fr84],[12,3100886398,1798071639,10767332907,2420096091,483795700080,242219168808,1109581404,1382159903,843570819,3302908890,1047611604,(-538596872),(-1615774440)]⟩,⟨[fr33,fr2,fr30,fr3,fr85,fr5,fr86,fr79,fr76,fr77,fr87,fr88,fr89,fr12],[18,4256808,958386605,12520855224,321318768,1664372106,295968841,3390394156,4895500365,4954363335,(-5268625294),807887220,7902925809,363328753212]⟩,⟨[fr33,fr2,fr3,fr14,fr18,fr5,fr86,fr79,fr76,fr73,fr87,fr88,fr89,fr94],[6,6393024204,4173618408,120948925020,160659384,554790702,311012226,543944485,1631833455,1651454445,(-2714369720),269295740,4870093382,798542846]⟩,⟨[fr33,fr26,fr13,fr2,fr3,fr4,fr15,fr18,fr5,fr76,fr77,fr87,fr88,fr104],[30,9134375898,6568418952,13966889826,20698612704,8123480082,1209489250200,605547922020,2773953510,4182166902,(-4182166902),(-11057292704),1346478700,4146479709]⟩,⟨[fr33,fr26,fr13,fr3,fr15,fr18,fr6,fr77,fr36,fr87,fr88,fr105,fr106,fr107],[6,2663308560,6235942584,7437285318,241897850040,121109584404,6546954810,6546954810,7051139622,12555317840,269295740,12305646984,5992164108,1631833455]⟩,⟨[fr33,fr26,fr2,fr3,fr4,fr15,fr18,fr79,fr77,fr87,fr88,fr105,fr108,fr109],[3,1276548744,2379739557,2242315317,1476327342,120948925020,60554792202,55105536,165316608,(-159084818),134647870,1082196024,277395351,1320821229]⟩,⟨[fr33,fr26,fr13,fr3,fr15,fr18,fr6,fr77,fr80,fr36,fr87,fr88,fr108,fr110],[3,689619484,1512884302,3718642659,120948925020,60554792202,36556960,36556960,321017398,3525569811,1087887622,134647870,240838391,1631833455]⟩,⟨[fr33,fr26,fr13,fr3,fr4,fr15,fr18,fr5,fr72,fr79,fr76,fr77,fr36,fr111],[12,3100886398,1798071639,10767332907,2420096091,483795700080,242219168808,1109581404,1077177568,1382159903,843570819,3302908890,1047611604,538596872]⟩,⟨[fr33,fr26,fr13,fr3,fr4,fr14,fr5,fr72,fr35,fr77,fr55,fr112,fr57,fr78],[10,4438847600,2189472984,8293593202,4101882328,201849307340,924651170,1346478700,4134590468,(-1394055634),(-4655629942),(-1394055634),535531280,1382159903]⟩,⟨[fr33,fr1,fr26,fr13,fr3,fr14,fr5,fr77,fr73,fr55,fr112,fr57,fr75,fr82],[6,807887220,2663308560,2134060256,7437285318,121109584404,554790702,2445072482,4101882328,(-9356389690),2445072482,321318768,1631833455,4890144664]⟩,⟨[fr33,fr26,fr13,fr3,fr4,fr14,fr5,fr77,fr73,fr55,fr112,fr57,fr83,fr84],[6,2663308560,1590115771,5805451863,1631833455,121109584404,554790702,269294542,1382159903,(-5004833810),269294542,321318768,(-269298436),(-807887220)]⟩,⟨[fr33,fr26,fr13,fr3,fr4,fr14,fr5,fr77,fr73,fr55,fr112,fr57,fr87,fr88],[6,2663308560,1590115771,5805451863,1631833455,121109584404,554790702,269294542,1382159903,(-5004833810),269294542,321318768,(-2696),269295740]⟩,⟨[fr33,fr26,fr13,fr3,fr4,fr14,fr5,fr72,fr77,fr73,fr55,fr112,fr57,fr111],[6,2663308560,1590115771,5805451863,1631833455,121109584404,554790702,538588784,269294542,1382159903,(-5004833810),269294542,321318768,269298436]⟩]
private theorem frk6:FQ.allOk 13 frc6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE128_2_63:EvenRules53 128 ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 0 ζ h.q.hc h.q.hv.1 h.bi h.so yn ay ez ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay az d0x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.so un ut yn hg d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 1 ζ h.q.hc h.q.hv.1 h.q.hs h.so un ut ue yn hg d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so re un ut yn hg d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 h.q.hv.2 hw d2x0 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 2 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d1x0 d4x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 3 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d2x0 d3x0 d3x3 d3x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d2x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut yn cm hg high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn hg la high.eq d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 14 ζ h.q.hc h.q.hi h.bi un ut ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 15 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 r (256) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 16 ζ h.q.hv.1 h.q.hv.2 h.bi av yn ie lm la high.eq d2x0 d2x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 17 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 h.q.he.2 h.q.ha lm high.eq high.w2 d2x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk0 0 h.q.hi d0x0 d3x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 18 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 19 ζ h.q.he.2 h.q.hi h.bi un ut ay high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
      ·rcases step53 k (256) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 20 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut lm high.eq d2x0 d2x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 21 ζ h.q.he.2 h.q.hi h.bi un ut ay high.eq high.w5 d0x0 d2x0 d2x1 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 22 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 23 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 25 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 26 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 27 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
