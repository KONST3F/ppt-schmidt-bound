import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,13/1024,133/160,1603/1920,115/256,15/32⟩ := coverOfChecked ⟨decode "XBTDaaBTDXaaXaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,115/256,235/512⟩ := coverOfChecked ⟨decode "BDaaDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,235/512,15/32⟩ := coverOfChecked ⟨decode "BDTXaaDba", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,115/256,15/32⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨3/256,13/1024,133/160,161/192,115/256,15/32⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,115/256,15/32⟩ := coverOfChecked ⟨decode "XBbaBDaaDaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,115/256,15/32⟩ := coverOfChecked ⟨decode "XBbaBDaaDaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨13/1024,7/512,133/160,161/192,115/256,15/32⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier50 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,115/256,15/32⟩ := joinCovers .beta node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
