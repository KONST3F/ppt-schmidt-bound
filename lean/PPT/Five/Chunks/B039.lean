import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/128,5/512,203/240,413/480,25/64,55/128⟩ := coverOfChecked ⟨decode "DTXBTDTTBTDTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,25/64,105/256⟩ := coverOfChecked ⟨decode "BDTaDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,105/256,55/128⟩ := coverOfChecked ⟨decode "BDTXaBTaDXaaXaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,25/64,55/128⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,25/64,105/256⟩ := coverOfChecked ⟨decode "BDaaDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,105/256,55/128⟩ := coverOfChecked ⟨decode "BDXaaXaaDaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,25/64,55/128⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨5/512,3/256,203/240,413/480,25/64,55/128⟩ := joinCovers .delta node3 node6 (by decide +kernel) (by decide +kernel)
theorem frontier55 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,25/64,55/128⟩ := joinCovers .beta node0 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
