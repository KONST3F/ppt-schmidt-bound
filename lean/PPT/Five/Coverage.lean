import PPT.Five.Chunks.B000
import PPT.Five.Chunks.B001
import PPT.Five.Chunks.B002
import PPT.Five.Chunks.B003
import PPT.Five.Chunks.B004
import PPT.Five.Chunks.B005
import PPT.Five.Chunks.B006
import PPT.Five.Chunks.B007
import PPT.Five.Chunks.B008
import PPT.Five.Chunks.B009
import PPT.Five.Chunks.B010
import PPT.Five.Chunks.B011
import PPT.Five.Chunks.B012
import PPT.Five.Chunks.B013
import PPT.Five.Chunks.B014
import PPT.Five.Chunks.B015
import PPT.Five.Chunks.B016
import PPT.Five.Chunks.B017
import PPT.Five.Chunks.B018
import PPT.Five.Chunks.B019
import PPT.Five.Chunks.B020
import PPT.Five.Chunks.B021
import PPT.Five.Chunks.B022
import PPT.Five.Chunks.B023
import PPT.Five.Chunks.B024
import PPT.Five.Chunks.B025
import PPT.Five.Chunks.B026
import PPT.Five.Chunks.B027
import PPT.Five.Chunks.B028
import PPT.Five.Chunks.B029
import PPT.Five.Chunks.B030
import PPT.Five.Chunks.B031
import PPT.Five.Chunks.B032
import PPT.Five.Chunks.B033
import PPT.Five.Chunks.B034
import PPT.Five.Chunks.B035
import PPT.Five.Chunks.B036
import PPT.Five.Chunks.B037
import PPT.Five.Chunks.B038
import PPT.Five.Chunks.B039
import PPT.Five.Chunks.B040
import PPT.Five.Chunks.B041
import PPT.Five.Chunks.B042
import PPT.Five.Chunks.B043
import PPT.Five.Chunks.B044
import PPT.Five.Chunks.B045
import PPT.Five.Chunks.B046
import PPT.Five.Chunks.B047
import PPT.Five.Chunks.B048
import PPT.Five.Chunks.B049
import PPT.Five.Chunks.B050
import PPT.Five.Chunks.B051
import PPT.Five.Chunks.B052
import PPT.Five.Chunks.B053
import PPT.Five.Chunks.B054
import PPT.Five.Chunks.B055
import PPT.Five.Chunks.B056
import PPT.Five.Chunks.B057
import PPT.Five.Chunks.B058
import PPT.Five.Chunks.B059
import PPT.Five.Chunks.B060
import PPT.Five.Chunks.B061
import PPT.Five.Chunks.B062
import PPT.Five.Chunks.B063
import PPT.Five.Chunks.B064
import PPT.Five.Chunks.B065
import PPT.Five.Chunks.B066
import PPT.Five.Chunks.B067
import PPT.Five.Chunks.B068
import PPT.Five.Chunks.B069
import PPT.Five.Chunks.B070
import PPT.Five.Chunks.B071
import PPT.Five.Chunks.B072
import PPT.Five.Chunks.B073
import PPT.Five.Chunks.B074
import PPT.Five.Chunks.B075
import PPT.Five.Chunks.B076
import PPT.Five.Chunks.B077
import PPT.Five.Chunks.B078
import PPT.Five.Chunks.B079
import PPT.Five.Chunks.B080
import PPT.Five.Chunks.B081
import PPT.Five.Chunks.B082
import PPT.Five.Chunks.B083
import PPT.Five.Chunks.B084
import PPT.Five.Chunks.B085
import PPT.Five.Chunks.B086
import PPT.Five.Chunks.B087
import PPT.Five.Chunks.B088
import PPT.Five.Chunks.B089
import PPT.Five.Chunks.B090
import PPT.Five.Chunks.B091
import PPT.Five.Chunks.B092
import PPT.Five.Chunks.B093
import PPT.Five.Chunks.B094
import PPT.Five.Chunks.B095
import PPT.Five.Chunks.B096
import PPT.Five.Chunks.B097
import PPT.Five.Chunks.B098
import PPT.Five.Chunks.B099
import PPT.Five.Chunks.B100
import PPT.Five.Chunks.B101
import PPT.Five.Chunks.B102
import PPT.Five.Chunks.B103
import PPT.Five.Chunks.B104
import PPT.Five.Chunks.B105
import PPT.Five.Chunks.B106
import PPT.Five.Chunks.B107
import PPT.Five.Chunks.B108
import PPT.Five.Chunks.B109
import PPT.Five.Chunks.B110
import PPT.Five.Chunks.B111
import PPT.Five.Chunks.B112
import PPT.Five.Chunks.B113
import PPT.Five.Chunks.B114
import PPT.Five.Chunks.B115
import PPT.Five.Chunks.B116
import PPT.Five.Chunks.B117
import PPT.Five.Chunks.B118
import PPT.Five.Chunks.B119
import PPT.Five.Chunks.B120
import PPT.Five.Chunks.B121
import PPT.Five.Chunks.B122
import PPT.Five.Chunks.B123
import PPT.Five.Chunks.B124
import PPT.Five.Chunks.B125
import PPT.Five.Chunks.B126
import PPT.Five.Chunks.B127
import PPT.Five.Chunks.B128
import PPT.Five.Chunks.B129
import PPT.Five.Chunks.B130
import PPT.Five.Chunks.B131
import PPT.Five.Chunks.B132
import PPT.Five.Chunks.B133
import PPT.Five.Chunks.B134
import PPT.Five.Chunks.B135
import PPT.Five.Chunks.B136
import PPT.Five.Chunks.B137
import PPT.Five.Chunks.B138
import PPT.Five.Chunks.B139
import PPT.Five.Chunks.B140
import PPT.Five.Chunks.B141
import PPT.Five.Chunks.B142
import PPT.Five.Chunks.B143
import PPT.Five.Chunks.B144
import PPT.Five.Chunks.B145
import PPT.Five.Chunks.B146
import PPT.Five.Chunks.B147
import PPT.Five.Chunks.B148
import PPT.Five.Chunks.B149
namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem merge0 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,15/32,65/128⟩ := joinCovers .beta frontier8 frontier9 (by decide +kernel) (by decide +kernel)
private theorem merge1 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,135/256,35/64⟩ := joinCovers .beta frontier12 frontier13 (by decide +kernel) (by decide +kernel)
private theorem merge2 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,65/128,35/64⟩ := joinCovers .x frontier11 merge1 (by decide +kernel) (by decide +kernel)
private theorem merge3 : LocalCover 1 ⟨1/64,9/512,77/96,49/60,65/128,35/64⟩ := joinCovers .delta frontier10 merge2 (by decide +kernel) (by decide +kernel)
private theorem merge4 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,65/128,35/64⟩ := joinCovers .x frontier15 frontier16 (by decide +kernel) (by decide +kernel)
private theorem merge5 : LocalCover 1 ⟨9/512,5/256,77/96,49/60,65/128,35/64⟩ := joinCovers .delta frontier14 merge4 (by decide +kernel) (by decide +kernel)
private theorem merge6 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,65/128,35/64⟩ := joinCovers .beta merge3 merge5 (by decide +kernel) (by decide +kernel)
private theorem merge7 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,15/32,35/64⟩ := joinCovers .x merge0 merge6 (by decide +kernel) (by decide +kernel)
private theorem merge8 : LocalCover 1 ⟨1/64,5/256,63/80,49/60,15/32,35/64⟩ := joinCovers .delta frontier7 merge7 (by decide +kernel) (by decide +kernel)
private theorem merge9 : LocalCover 1 ⟨5/256,3/128,77/96,49/60,65/128,35/64⟩ := joinCovers .beta frontier19 frontier20 (by decide +kernel) (by decide +kernel)
private theorem merge10 : LocalCover 1 ⟨5/256,3/128,77/96,49/60,15/32,35/64⟩ := joinCovers .x frontier18 merge9 (by decide +kernel) (by decide +kernel)
private theorem merge11 : LocalCover 1 ⟨5/256,3/128,63/80,49/60,15/32,35/64⟩ := joinCovers .delta frontier17 merge10 (by decide +kernel) (by decide +kernel)
private theorem merge12 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,15/32,35/64⟩ := joinCovers .beta merge8 merge11 (by decide +kernel) (by decide +kernel)
private theorem merge13 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,35/64,75/128⟩ := joinCovers .x frontier23 frontier24 (by decide +kernel) (by decide +kernel)
private theorem merge14 : LocalCover 1 ⟨1/64,9/512,77/96,49/60,35/64,75/128⟩ := joinCovers .delta frontier22 merge13 (by decide +kernel) (by decide +kernel)
private theorem merge15 : LocalCover 1 ⟨9/512,5/256,77/96,49/60,35/64,75/128⟩ := joinCovers .delta frontier25 frontier26 (by decide +kernel) (by decide +kernel)
private theorem merge16 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,35/64,75/128⟩ := joinCovers .beta merge14 merge15 (by decide +kernel) (by decide +kernel)
private theorem merge17 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,35/64,5/8⟩ := joinCovers .x merge16 frontier27 (by decide +kernel) (by decide +kernel)
private theorem merge18 : LocalCover 1 ⟨1/64,5/256,63/80,49/60,35/64,5/8⟩ := joinCovers .delta frontier21 merge17 (by decide +kernel) (by decide +kernel)
private theorem merge19 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,35/64,5/8⟩ := joinCovers .x frontier28 frontier29 (by decide +kernel) (by decide +kernel)
private theorem merge20 : LocalCover 1 ⟨5/256,3/128,77/96,49/60,35/64,5/8⟩ := joinCovers .x frontier30 frontier31 (by decide +kernel) (by decide +kernel)
private theorem merge21 : LocalCover 1 ⟨5/256,3/128,63/80,49/60,35/64,5/8⟩ := joinCovers .delta merge19 merge20 (by decide +kernel) (by decide +kernel)
private theorem merge22 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,35/64,5/8⟩ := joinCovers .beta merge18 merge21 (by decide +kernel) (by decide +kernel)
private theorem merge23 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,15/32,5/8⟩ := joinCovers .x merge12 merge22 (by decide +kernel) (by decide +kernel)
private theorem merge24 : LocalCover 1 ⟨1/64,3/128,91/120,49/60,15/32,5/8⟩ := joinCovers .delta frontier6 merge23 (by decide +kernel) (by decide +kernel)
private theorem merge25 : LocalCover 1 ⟨3/128,1/32,91/120,63/80,15/32,5/8⟩ := joinCovers .x frontier32 frontier33 (by decide +kernel) (by decide +kernel)
private theorem merge26 : LocalCover 1 ⟨3/128,1/32,63/80,49/60,15/32,35/64⟩ := joinCovers .beta frontier34 frontier35 (by decide +kernel) (by decide +kernel)
private theorem merge27 : LocalCover 1 ⟨3/128,7/256,63/80,49/60,35/64,5/8⟩ := joinCovers .delta frontier36 frontier37 (by decide +kernel) (by decide +kernel)
private theorem merge28 : LocalCover 1 ⟨3/128,1/32,63/80,49/60,35/64,5/8⟩ := joinCovers .beta merge27 frontier38 (by decide +kernel) (by decide +kernel)
private theorem merge29 : LocalCover 1 ⟨3/128,1/32,63/80,49/60,15/32,5/8⟩ := joinCovers .x merge26 merge28 (by decide +kernel) (by decide +kernel)
private theorem merge30 : LocalCover 1 ⟨3/128,1/32,91/120,49/60,15/32,5/8⟩ := joinCovers .delta merge25 merge29 (by decide +kernel) (by decide +kernel)
private theorem merge31 : LocalCover 1 ⟨1/64,1/32,91/120,49/60,15/32,5/8⟩ := joinCovers .beta merge24 merge30 (by decide +kernel) (by decide +kernel)
private theorem merge32 : LocalCover 1 ⟨1/64,1/32,91/120,49/60,5/16,5/8⟩ := joinCovers .x frontier5 merge31 (by decide +kernel) (by decide +kernel)
private theorem merge33 : LocalCover 1 ⟨1/64,1/32,7/10,49/60,5/16,5/8⟩ := joinCovers .delta frontier4 merge32 (by decide +kernel) (by decide +kernel)
private theorem merge34 : LocalCover 1 ⟨0,1/32,7/10,49/60,5/16,5/8⟩ := joinCovers .beta frontier3 merge33 (by decide +kernel) (by decide +kernel)
private theorem merge35 : LocalCover 1 ⟨0,1/32,7/10,49/60,0,5/8⟩ := joinCovers .x frontier2 merge34 (by decide +kernel) (by decide +kernel)
private theorem merge36 : LocalCover 1 ⟨1/128,3/256,133/160,203/240,25/64,15/32⟩ := joinCovers .x frontier43 frontier44 (by decide +kernel) (by decide +kernel)
private theorem merge37 : LocalCover 1 ⟨1/128,3/256,49/60,203/240,25/64,15/32⟩ := joinCovers .delta frontier42 merge36 (by decide +kernel) (by decide +kernel)
private theorem merge38 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,55/128,15/32⟩ := joinCovers .beta frontier46 frontier47 (by decide +kernel) (by decide +kernel)
private theorem merge39 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,25/64,15/32⟩ := joinCovers .x frontier45 merge38 (by decide +kernel) (by decide +kernel)
private theorem merge40 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,55/128,15/32⟩ := joinCovers .x frontier49 frontier50 (by decide +kernel) (by decide +kernel)
private theorem merge41 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,55/128,15/32⟩ := joinCovers .x frontier51 frontier52 (by decide +kernel) (by decide +kernel)
private theorem merge42 : LocalCover 1 ⟨3/256,7/512,133/160,203/240,55/128,15/32⟩ := joinCovers .delta merge40 merge41 (by decide +kernel) (by decide +kernel)
private theorem merge43 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,55/128,15/32⟩ := joinCovers .beta merge42 frontier53 (by decide +kernel) (by decide +kernel)
private theorem merge44 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,25/64,15/32⟩ := joinCovers .x frontier48 merge43 (by decide +kernel) (by decide +kernel)
private theorem merge45 : LocalCover 1 ⟨3/256,1/64,49/60,203/240,25/64,15/32⟩ := joinCovers .delta merge39 merge44 (by decide +kernel) (by decide +kernel)
private theorem merge46 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,25/64,15/32⟩ := joinCovers .beta merge37 merge45 (by decide +kernel) (by decide +kernel)
private theorem merge47 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,5/16,15/32⟩ := joinCovers .x frontier41 merge46 (by decide +kernel) (by decide +kernel)
private theorem merge48 : LocalCover 1 ⟨5/512,3/256,203/240,413/480,55/128,15/32⟩ := joinCovers .delta frontier57 frontier58 (by decide +kernel) (by decide +kernel)
private theorem merge49 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,55/128,15/32⟩ := joinCovers .beta frontier56 merge48 (by decide +kernel) (by decide +kernel)
private theorem merge50 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,25/64,15/32⟩ := joinCovers .x frontier55 merge49 (by decide +kernel) (by decide +kernel)
private theorem merge51 : LocalCover 1 ⟨1/128,3/256,203/240,7/8,25/64,15/32⟩ := joinCovers .delta merge50 frontier59 (by decide +kernel) (by decide +kernel)
private theorem merge52 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,25/64,15/32⟩ := joinCovers .x frontier60 frontier61 (by decide +kernel) (by decide +kernel)
private theorem merge53 : LocalCover 1 ⟨3/256,1/64,203/240,7/8,25/64,15/32⟩ := joinCovers .delta merge52 frontier62 (by decide +kernel) (by decide +kernel)
private theorem merge54 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,25/64,15/32⟩ := joinCovers .beta merge51 merge53 (by decide +kernel) (by decide +kernel)
private theorem merge55 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,5/16,15/32⟩ := joinCovers .x frontier54 merge54 (by decide +kernel) (by decide +kernel)
private theorem merge56 : LocalCover 1 ⟨1/128,1/64,49/60,7/8,5/16,15/32⟩ := joinCovers .delta merge47 merge55 (by decide +kernel) (by decide +kernel)
private theorem merge57 : LocalCover 1 ⟨0,1/64,49/60,7/8,5/16,15/32⟩ := joinCovers .beta frontier40 merge56 (by decide +kernel) (by decide +kernel)
private theorem merge58 : LocalCover 1 ⟨1/128,3/256,49/60,203/240,15/32,35/64⟩ := joinCovers .delta frontier64 frontier65 (by decide +kernel) (by decide +kernel)
private theorem merge59 : LocalCover 1 ⟨13/1024,7/512,791/960,133/160,15/32,125/256⟩ := joinCovers .delta frontier68 frontier69 (by decide +kernel) (by decide +kernel)
private theorem merge60 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,15/32,125/256⟩ := joinCovers .beta frontier67 merge59 (by decide +kernel) (by decide +kernel)
private theorem merge61 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,255/512,65/128⟩ := joinCovers .delta frontier73 frontier74 (by decide +kernel) (by decide +kernel)
private theorem merge62 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,255/512,65/128⟩ := joinCovers .beta frontier72 merge61 (by decide +kernel) (by decide +kernel)
private theorem merge63 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,125/256,65/128⟩ := joinCovers .x frontier71 merge62 (by decide +kernel) (by decide +kernel)
private theorem merge64 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,255/512,65/128⟩ := joinCovers .beta frontier76 frontier77 (by decide +kernel) (by decide +kernel)
private theorem merge65 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,125/256,65/128⟩ := joinCovers .x frontier75 merge64 (by decide +kernel) (by decide +kernel)
private theorem merge66 : LocalCover 1 ⟨13/1024,7/512,791/960,133/160,125/256,65/128⟩ := joinCovers .delta merge63 merge65 (by decide +kernel) (by decide +kernel)
private theorem merge67 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,125/256,65/128⟩ := joinCovers .beta frontier70 merge66 (by decide +kernel) (by decide +kernel)
private theorem merge68 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,15/32,65/128⟩ := joinCovers .x merge60 merge67 (by decide +kernel) (by decide +kernel)
private theorem merge69 : LocalCover 1 ⟨3/256,7/512,49/60,133/160,15/32,65/128⟩ := joinCovers .delta frontier66 merge68 (by decide +kernel) (by decide +kernel)
private theorem merge70 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,125/256,65/128⟩ := joinCovers .x frontier80 frontier81 (by decide +kernel) (by decide +kernel)
private theorem merge71 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,125/256,65/128⟩ := joinCovers .delta frontier79 merge70 (by decide +kernel) (by decide +kernel)
private theorem merge72 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,125/256,65/128⟩ := joinCovers .beta merge71 frontier82 (by decide +kernel) (by decide +kernel)
private theorem merge73 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,15/32,65/128⟩ := joinCovers .x frontier78 merge72 (by decide +kernel) (by decide +kernel)
private theorem merge74 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,125/256,65/128⟩ := joinCovers .x frontier84 frontier85 (by decide +kernel) (by decide +kernel)
private theorem merge75 : LocalCover 1 ⟨7/512,15/1024,791/960,133/160,125/256,65/128⟩ := joinCovers .delta merge74 frontier86 (by decide +kernel) (by decide +kernel)
private theorem merge76 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,125/256,65/128⟩ := joinCovers .beta merge75 frontier87 (by decide +kernel) (by decide +kernel)
private theorem merge77 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,15/32,65/128⟩ := joinCovers .x frontier83 merge76 (by decide +kernel) (by decide +kernel)
private theorem merge78 : LocalCover 1 ⟨7/512,1/64,49/60,133/160,15/32,65/128⟩ := joinCovers .delta merge73 merge77 (by decide +kernel) (by decide +kernel)
private theorem merge79 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,15/32,65/128⟩ := joinCovers .beta merge69 merge78 (by decide +kernel) (by decide +kernel)
private theorem merge80 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,65/128,265/512⟩ := joinCovers .delta frontier91 frontier92 (by decide +kernel) (by decide +kernel)
private theorem merge81 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,65/128,265/512⟩ := joinCovers .beta frontier90 merge80 (by decide +kernel) (by decide +kernel)
private theorem merge82 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,265/512,135/256⟩ := joinCovers .x frontier94 frontier95 (by decide +kernel) (by decide +kernel)
private theorem merge83 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,265/512,135/256⟩ := joinCovers .delta merge82 frontier96 (by decide +kernel) (by decide +kernel)
private theorem merge84 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,265/512,135/256⟩ := joinCovers .beta frontier93 merge83 (by decide +kernel) (by decide +kernel)
private theorem merge85 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,65/128,135/256⟩ := joinCovers .x merge81 merge84 (by decide +kernel) (by decide +kernel)
private theorem merge86 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,65/128,265/512⟩ := joinCovers .beta frontier97 frontier98 (by decide +kernel) (by decide +kernel)
private theorem merge87 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,65/128,135/256⟩ := joinCovers .x merge86 frontier99 (by decide +kernel) (by decide +kernel)
private theorem merge88 : LocalCover 1 ⟨13/1024,7/512,791/960,133/160,65/128,135/256⟩ := joinCovers .delta merge85 merge87 (by decide +kernel) (by decide +kernel)
private theorem merge89 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,65/128,135/256⟩ := joinCovers .beta frontier89 merge88 (by decide +kernel) (by decide +kernel)
private theorem merge90 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,135/256,275/512⟩ := joinCovers .beta frontier101 frontier102 (by decide +kernel) (by decide +kernel)
private theorem merge91 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,135/256,35/64⟩ := joinCovers .x merge90 frontier103 (by decide +kernel) (by decide +kernel)
private theorem merge92 : LocalCover 1 ⟨13/1024,7/512,791/960,133/160,135/256,35/64⟩ := joinCovers .delta merge91 frontier104 (by decide +kernel) (by decide +kernel)
private theorem merge93 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,135/256,35/64⟩ := joinCovers .beta frontier100 merge92 (by decide +kernel) (by decide +kernel)
private theorem merge94 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,65/128,35/64⟩ := joinCovers .x merge89 merge93 (by decide +kernel) (by decide +kernel)
private theorem merge95 : LocalCover 1 ⟨3/256,7/512,49/60,133/160,65/128,35/64⟩ := joinCovers .delta frontier88 merge94 (by decide +kernel) (by decide +kernel)
private theorem merge96 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,65/128,265/512⟩ := joinCovers .beta frontier106 frontier107 (by decide +kernel) (by decide +kernel)
private theorem merge97 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,265/512,135/256⟩ := joinCovers .beta frontier108 frontier109 (by decide +kernel) (by decide +kernel)
private theorem merge98 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,65/128,135/256⟩ := joinCovers .x merge96 merge97 (by decide +kernel) (by decide +kernel)
private theorem merge99 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,65/128,135/256⟩ := joinCovers .delta frontier105 merge98 (by decide +kernel) (by decide +kernel)
private theorem merge100 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,65/128,135/256⟩ := joinCovers .x frontier110 frontier111 (by decide +kernel) (by decide +kernel)
private theorem merge101 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,65/128,135/256⟩ := joinCovers .x frontier112 frontier113 (by decide +kernel) (by decide +kernel)
private theorem merge102 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,65/128,135/256⟩ := joinCovers .delta merge100 merge101 (by decide +kernel) (by decide +kernel)
private theorem merge103 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,65/128,135/256⟩ := joinCovers .beta merge99 merge102 (by decide +kernel) (by decide +kernel)
private theorem merge104 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,135/256,275/512⟩ := joinCovers .beta frontier115 frontier116 (by decide +kernel) (by decide +kernel)
private theorem merge105 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,135/256,35/64⟩ := joinCovers .x merge104 frontier117 (by decide +kernel) (by decide +kernel)
private theorem merge106 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,135/256,35/64⟩ := joinCovers .delta frontier114 merge105 (by decide +kernel) (by decide +kernel)
private theorem merge107 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,135/256,35/64⟩ := joinCovers .x frontier118 frontier119 (by decide +kernel) (by decide +kernel)
private theorem merge108 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,135/256,35/64⟩ := joinCovers .delta merge107 frontier120 (by decide +kernel) (by decide +kernel)
private theorem merge109 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,135/256,35/64⟩ := joinCovers .beta merge106 merge108 (by decide +kernel) (by decide +kernel)
private theorem merge110 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,65/128,35/64⟩ := joinCovers .x merge103 merge109 (by decide +kernel) (by decide +kernel)
private theorem merge111 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,65/128,135/256⟩ := joinCovers .x frontier121 frontier122 (by decide +kernel) (by decide +kernel)
private theorem merge112 : LocalCover 1 ⟨7/512,15/1024,791/960,133/160,65/128,135/256⟩ := joinCovers .delta merge111 frontier123 (by decide +kernel) (by decide +kernel)
private theorem merge113 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,65/128,135/256⟩ := joinCovers .beta merge112 frontier124 (by decide +kernel) (by decide +kernel)
private theorem merge114 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,135/256,35/64⟩ := joinCovers .x frontier125 frontier126 (by decide +kernel) (by decide +kernel)
private theorem merge115 : LocalCover 1 ⟨7/512,15/1024,791/960,133/160,135/256,35/64⟩ := joinCovers .delta merge114 frontier127 (by decide +kernel) (by decide +kernel)
private theorem merge116 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,135/256,35/64⟩ := joinCovers .beta merge115 frontier128 (by decide +kernel) (by decide +kernel)
private theorem merge117 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,65/128,35/64⟩ := joinCovers .x merge113 merge116 (by decide +kernel) (by decide +kernel)
private theorem merge118 : LocalCover 1 ⟨7/512,1/64,49/60,133/160,65/128,35/64⟩ := joinCovers .delta merge110 merge117 (by decide +kernel) (by decide +kernel)
private theorem merge119 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,65/128,35/64⟩ := joinCovers .beta merge95 merge118 (by decide +kernel) (by decide +kernel)
private theorem merge120 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,15/32,35/64⟩ := joinCovers .x merge79 merge119 (by decide +kernel) (by decide +kernel)
private theorem merge121 : LocalCover 1 ⟨3/256,13/1024,133/160,161/192,15/32,125/256⟩ := joinCovers .delta frontier129 frontier130 (by decide +kernel) (by decide +kernel)
private theorem merge122 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,15/32,125/256⟩ := joinCovers .beta merge121 frontier131 (by decide +kernel) (by decide +kernel)
private theorem merge123 : LocalCover 1 ⟨3/256,13/1024,133/160,161/192,125/256,65/128⟩ := joinCovers .delta frontier132 frontier133 (by decide +kernel) (by decide +kernel)
private theorem merge124 : LocalCover 1 ⟨13/1024,7/512,133/160,161/192,125/256,65/128⟩ := joinCovers .delta frontier134 frontier135 (by decide +kernel) (by decide +kernel)
private theorem merge125 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,125/256,65/128⟩ := joinCovers .beta merge123 merge124 (by decide +kernel) (by decide +kernel)
private theorem merge126 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,15/32,65/128⟩ := joinCovers .x merge122 merge125 (by decide +kernel) (by decide +kernel)
private theorem merge127 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,15/32,65/128⟩ := joinCovers .x frontier136 frontier137 (by decide +kernel) (by decide +kernel)
private theorem merge128 : LocalCover 1 ⟨3/256,7/512,133/160,203/240,15/32,65/128⟩ := joinCovers .delta merge126 merge127 (by decide +kernel) (by decide +kernel)
private theorem merge129 : LocalCover 1 ⟨7/512,1/64,133/160,203/240,15/32,65/128⟩ := joinCovers .delta frontier138 frontier139 (by decide +kernel) (by decide +kernel)
private theorem merge130 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,15/32,65/128⟩ := joinCovers .beta merge128 merge129 (by decide +kernel) (by decide +kernel)
private theorem merge131 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,65/128,135/256⟩ := joinCovers .beta frontier140 frontier141 (by decide +kernel) (by decide +kernel)
private theorem merge132 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,65/128,35/64⟩ := joinCovers .x merge131 frontier142 (by decide +kernel) (by decide +kernel)
private theorem merge133 : LocalCover 1 ⟨3/256,7/512,133/160,203/240,65/128,35/64⟩ := joinCovers .delta merge132 frontier143 (by decide +kernel) (by decide +kernel)
private theorem merge134 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,65/128,35/64⟩ := joinCovers .beta merge133 frontier144 (by decide +kernel) (by decide +kernel)
private theorem merge135 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,15/32,35/64⟩ := joinCovers .x merge130 merge134 (by decide +kernel) (by decide +kernel)
private theorem merge136 : LocalCover 1 ⟨3/256,1/64,49/60,203/240,15/32,35/64⟩ := joinCovers .delta merge120 merge135 (by decide +kernel) (by decide +kernel)
private theorem merge137 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,15/32,35/64⟩ := joinCovers .beta merge58 merge136 (by decide +kernel) (by decide +kernel)
private theorem merge138 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,35/64,145/256⟩ := joinCovers .delta frontier148 frontier149 (by decide +kernel) (by decide +kernel)
private theorem merge139 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,35/64,145/256⟩ := joinCovers .beta frontier147 merge138 (by decide +kernel) (by decide +kernel)
private theorem merge140 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,35/64,75/128⟩ := joinCovers .x merge139 frontier150 (by decide +kernel) (by decide +kernel)
private theorem merge141 : LocalCover 1 ⟨7/512,1/64,49/60,133/160,35/64,75/128⟩ := joinCovers .delta merge140 frontier151 (by decide +kernel) (by decide +kernel)
private theorem merge142 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,35/64,75/128⟩ := joinCovers .beta frontier146 merge141 (by decide +kernel) (by decide +kernel)
private theorem merge143 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,35/64,5/8⟩ := joinCovers .x merge142 frontier152 (by decide +kernel) (by decide +kernel)
private theorem merge144 : LocalCover 1 ⟨3/256,1/64,49/60,203/240,35/64,5/8⟩ := joinCovers .delta merge143 frontier153 (by decide +kernel) (by decide +kernel)
private theorem merge145 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,35/64,5/8⟩ := joinCovers .beta frontier145 merge144 (by decide +kernel) (by decide +kernel)
private theorem merge146 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,15/32,5/8⟩ := joinCovers .x merge137 merge145 (by decide +kernel) (by decide +kernel)
private theorem merge147 : LocalCover 1 ⟨1/128,3/256,203/240,7/8,15/32,35/64⟩ := joinCovers .delta frontier154 frontier155 (by decide +kernel) (by decide +kernel)
private theorem merge148 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,15/32,35/64⟩ := joinCovers .beta merge147 frontier156 (by decide +kernel) (by decide +kernel)
private theorem merge149 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,15/32,5/8⟩ := joinCovers .x merge148 frontier157 (by decide +kernel) (by decide +kernel)
private theorem merge150 : LocalCover 1 ⟨1/128,1/64,49/60,7/8,15/32,5/8⟩ := joinCovers .delta merge146 merge149 (by decide +kernel) (by decide +kernel)
private theorem merge151 : LocalCover 1 ⟨0,1/64,49/60,7/8,15/32,5/8⟩ := joinCovers .beta frontier63 merge150 (by decide +kernel) (by decide +kernel)
private theorem merge152 : LocalCover 1 ⟨0,1/64,49/60,7/8,5/16,5/8⟩ := joinCovers .x merge57 merge151 (by decide +kernel) (by decide +kernel)
private theorem merge153 : LocalCover 1 ⟨0,1/64,7/8,14/15,5/16,15/32⟩ := joinCovers .beta frontier158 frontier159 (by decide +kernel) (by decide +kernel)
private theorem merge154 : LocalCover 1 ⟨0,1/64,7/8,14/15,5/16,5/8⟩ := joinCovers .x merge153 frontier160 (by decide +kernel) (by decide +kernel)
private theorem merge155 : LocalCover 1 ⟨0,1/64,49/60,14/15,5/16,5/8⟩ := joinCovers .delta merge152 merge154 (by decide +kernel) (by decide +kernel)
private theorem merge156 : LocalCover 1 ⟨1/64,5/256,49/60,203/240,25/64,15/32⟩ := joinCovers .delta frontier162 frontier163 (by decide +kernel) (by decide +kernel)
private theorem merge157 : LocalCover 1 ⟨1/64,3/128,49/60,203/240,25/64,15/32⟩ := joinCovers .beta merge156 frontier164 (by decide +kernel) (by decide +kernel)
private theorem merge158 : LocalCover 1 ⟨1/64,3/128,49/60,203/240,5/16,15/32⟩ := joinCovers .x frontier161 merge157 (by decide +kernel) (by decide +kernel)
private theorem merge159 : LocalCover 1 ⟨1/64,3/128,49/60,7/8,5/16,15/32⟩ := joinCovers .delta merge158 frontier165 (by decide +kernel) (by decide +kernel)
private theorem merge160 : LocalCover 1 ⟨1/64,1/32,49/60,7/8,5/16,15/32⟩ := joinCovers .beta merge159 frontier166 (by decide +kernel) (by decide +kernel)
private theorem merge161 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,15/32,65/128⟩ := joinCovers .x frontier167 frontier168 (by decide +kernel) (by decide +kernel)
private theorem merge162 : LocalCover 1 ⟨1/64,9/512,49/60,133/160,15/32,65/128⟩ := joinCovers .delta merge161 frontier169 (by decide +kernel) (by decide +kernel)
private theorem merge163 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,15/32,65/128⟩ := joinCovers .beta merge162 frontier170 (by decide +kernel) (by decide +kernel)
private theorem merge164 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,65/128,135/256⟩ := joinCovers .beta frontier171 frontier172 (by decide +kernel) (by decide +kernel)
private theorem merge165 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,135/256,35/64⟩ := joinCovers .beta frontier173 frontier174 (by decide +kernel) (by decide +kernel)
private theorem merge166 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,65/128,35/64⟩ := joinCovers .x merge164 merge165 (by decide +kernel) (by decide +kernel)
private theorem merge167 : LocalCover 1 ⟨1/64,9/512,49/60,133/160,65/128,35/64⟩ := joinCovers .delta merge166 frontier175 (by decide +kernel) (by decide +kernel)
private theorem merge168 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,65/128,35/64⟩ := joinCovers .beta merge167 frontier176 (by decide +kernel) (by decide +kernel)
private theorem merge169 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,15/32,35/64⟩ := joinCovers .x merge163 merge168 (by decide +kernel) (by decide +kernel)
private theorem merge170 : LocalCover 1 ⟨1/64,5/256,49/60,203/240,15/32,35/64⟩ := joinCovers .delta merge169 frontier177 (by decide +kernel) (by decide +kernel)
private theorem merge171 : LocalCover 1 ⟨1/64,3/128,49/60,203/240,15/32,35/64⟩ := joinCovers .beta merge170 frontier178 (by decide +kernel) (by decide +kernel)
private theorem merge172 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,35/64,75/128⟩ := joinCovers .beta frontier179 frontier180 (by decide +kernel) (by decide +kernel)
private theorem merge173 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,35/64,5/8⟩ := joinCovers .x merge172 frontier181 (by decide +kernel) (by decide +kernel)
private theorem merge174 : LocalCover 1 ⟨1/64,5/256,49/60,203/240,35/64,5/8⟩ := joinCovers .delta merge173 frontier182 (by decide +kernel) (by decide +kernel)
private theorem merge175 : LocalCover 1 ⟨1/64,3/128,49/60,203/240,35/64,5/8⟩ := joinCovers .beta merge174 frontier183 (by decide +kernel) (by decide +kernel)
private theorem merge176 : LocalCover 1 ⟨1/64,3/128,49/60,203/240,15/32,5/8⟩ := joinCovers .x merge171 merge175 (by decide +kernel) (by decide +kernel)
private theorem merge177 : LocalCover 1 ⟨1/64,3/128,49/60,7/8,15/32,5/8⟩ := joinCovers .delta merge176 frontier184 (by decide +kernel) (by decide +kernel)
private theorem merge178 : LocalCover 1 ⟨1/64,1/32,49/60,7/8,15/32,5/8⟩ := joinCovers .beta merge177 frontier185 (by decide +kernel) (by decide +kernel)
private theorem merge179 : LocalCover 1 ⟨1/64,1/32,49/60,7/8,5/16,5/8⟩ := joinCovers .x merge160 merge178 (by decide +kernel) (by decide +kernel)
private theorem merge180 : LocalCover 1 ⟨1/64,1/32,49/60,14/15,5/16,5/8⟩ := joinCovers .delta merge179 frontier186 (by decide +kernel) (by decide +kernel)
private theorem merge181 : LocalCover 1 ⟨0,1/32,49/60,14/15,5/16,5/8⟩ := joinCovers .beta merge155 merge180 (by decide +kernel) (by decide +kernel)
private theorem merge182 : LocalCover 1 ⟨0,1/32,49/60,14/15,0,5/8⟩ := joinCovers .x frontier39 merge181 (by decide +kernel) (by decide +kernel)
private theorem merge183 : LocalCover 1 ⟨0,1/32,7/10,14/15,0,5/8⟩ := joinCovers .delta merge35 merge182 (by decide +kernel) (by decide +kernel)
private theorem merge184 : LocalCover 1 ⟨1/32,3/64,91/120,49/60,15/32,5/8⟩ := joinCovers .beta frontier190 frontier191 (by decide +kernel) (by decide +kernel)
private theorem merge185 : LocalCover 1 ⟨1/32,3/64,91/120,49/60,5/16,5/8⟩ := joinCovers .x frontier189 merge184 (by decide +kernel) (by decide +kernel)
private theorem merge186 : LocalCover 1 ⟨1/32,3/64,7/10,49/60,5/16,5/8⟩ := joinCovers .delta frontier188 merge185 (by decide +kernel) (by decide +kernel)
private theorem merge187 : LocalCover 1 ⟨1/32,1/16,7/10,49/60,5/16,5/8⟩ := joinCovers .beta merge186 frontier192 (by decide +kernel) (by decide +kernel)
private theorem merge188 : LocalCover 1 ⟨1/32,1/16,7/10,49/60,0,5/8⟩ := joinCovers .x frontier187 merge187 (by decide +kernel) (by decide +kernel)
private theorem merge189 : LocalCover 1 ⟨1/32,1/16,7/10,14/15,0,5/8⟩ := joinCovers .delta merge188 frontier193 (by decide +kernel) (by decide +kernel)
private theorem merge190 : LocalCover 1 ⟨0,1/16,7/10,14/15,0,5/8⟩ := joinCovers .beta merge183 merge189 (by decide +kernel) (by decide +kernel)
private theorem merge191 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,5/8,25/32⟩ := joinCovers .x frontier197 frontier198 (by decide +kernel) (by decide +kernel)
private theorem merge192 : LocalCover 1 ⟨1/64,3/128,91/120,49/60,5/8,25/32⟩ := joinCovers .delta frontier196 merge191 (by decide +kernel) (by decide +kernel)
private theorem merge193 : LocalCover 1 ⟨1/64,1/32,91/120,49/60,5/8,25/32⟩ := joinCovers .beta merge192 frontier199 (by decide +kernel) (by decide +kernel)
private theorem merge194 : LocalCover 1 ⟨1/64,1/32,91/120,49/60,5/8,15/16⟩ := joinCovers .x merge193 frontier200 (by decide +kernel) (by decide +kernel)
private theorem merge195 : LocalCover 1 ⟨1/64,1/32,7/10,49/60,5/8,15/16⟩ := joinCovers .delta frontier195 merge194 (by decide +kernel) (by decide +kernel)
private theorem merge196 : LocalCover 1 ⟨0,1/32,7/10,49/60,5/8,15/16⟩ := joinCovers .beta frontier194 merge195 (by decide +kernel) (by decide +kernel)
private theorem merge197 : LocalCover 1 ⟨0,1/32,7/10,49/60,5/8,5/4⟩ := joinCovers .x merge196 frontier201 (by decide +kernel) (by decide +kernel)
private theorem merge198 : LocalCover 1 ⟨0,1/32,7/10,14/15,5/8,5/4⟩ := joinCovers .delta merge197 frontier202 (by decide +kernel) (by decide +kernel)
private theorem merge199 : LocalCover 1 ⟨0,1/16,7/10,14/15,5/8,5/4⟩ := joinCovers .beta merge198 frontier203 (by decide +kernel) (by decide +kernel)
private theorem merge200 : LocalCover 1 ⟨0,1/16,7/10,14/15,0,5/4⟩ := joinCovers .x merge190 merge199 (by decide +kernel) (by decide +kernel)
private theorem merge201 : LocalCover 1 ⟨0,1/16,7/15,14/15,0,5/4⟩ := joinCovers .delta frontier1 merge200 (by decide +kernel) (by decide +kernel)
private theorem merge202 : LocalCover 1 ⟨1/16,1/8,7/15,14/15,0,5/4⟩ := joinCovers .delta frontier204 frontier205 (by decide +kernel) (by decide +kernel)
private theorem merge203 : LocalCover 1 ⟨0,1/8,7/15,14/15,0,5/4⟩ := joinCovers .beta merge201 merge202 (by decide +kernel) (by decide +kernel)
private theorem merge204 : LocalCover 1 ⟨0,1/8,7/15,14/15,0,5/2⟩ := joinCovers .x merge203 frontier206 (by decide +kernel) (by decide +kernel)
private theorem merge205 : LocalCover 1 ⟨0,1/8,0,14/15,0,5/2⟩ := joinCovers .delta frontier0 merge204 (by decide +kernel) (by decide +kernel)
private theorem merge206 : LocalCover 1 ⟨0,1/4,0,14/15,0,5/2⟩ := joinCovers .beta merge205 frontier207 (by decide +kernel) (by decide +kernel)
private theorem merge207 : LocalCover 1 ⟨0,1/4,0,14/15,0,5⟩ := joinCovers .x merge206 frontier208 (by decide +kernel) (by decide +kernel)
theorem checked1 : LocalCover 1 rootBox := merge207
theorem checked3 : LocalCover 3 rootBox := frontier209
theorem checked5 : LocalCover 5 rootBox := frontier210

/-- Each cut in a complete closed bisection lands in a successful rational leaf.
    This does NOT yet transfer the analytic mixed-mode hypotheses into Lean. -/
theorem finite_five_cover {v : Nat} (hv : v=1 ∨ v=3 ∨ v=5)
    (pt : Point) (hin : Inside pt rootBox) :
    ∃ b r, Descends rootBox b ∧ Inside pt b ∧ accepts v b r = true := by
  rcases hv with rfl | rfl | rfl
  · exact checked1 .refl pt hin
  · exact checked3 .refl pt hin
  · exact checked5 .refl pt hin

#print axioms primitiveTable_sound
#print axioms root_enclosure
#print axioms finite_five_cover
end PPT.Five
