import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01101010 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.splitZ (.vertex 376961023) (.vertex 309852159)) .sym)) (.splitP .sym (.splitQ (.vertex 376961023) .sym)))
theorem AllVertexPart_r01101010 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01101010 _ (by decide +kernel)
#print axioms AllVertexPart_r01101010
private def cert_AllVertexPart_r01101011 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.splitZ (.vertex 460584959) (.vertex 2608592895)) .sym)) (.splitP .sym (.splitQ (.splitZ (.vertex 460584959) (.vertex 2608592895)) .sym)))
theorem AllVertexPart_r01101011 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01101011 _ (by decide +kernel)
#print axioms AllVertexPart_r01101011
end FourBernoulliIntervals
