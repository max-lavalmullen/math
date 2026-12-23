import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r10100101 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.splitZ (.vertex 2012741631) (.vertex 4294967295)) .sym)) (.splitP .sym (.splitQ (.splitZ (.vertex 1744829951) (.vertex 4026400255)) .sym)))
theorem AllVertexPart_r10100101 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10100101 _ (by decide +kernel)
#print axioms AllVertexPart_r10100101
private def cert_AllVertexPart_r1010011 : BernAllVtxCert := .sym
theorem AllVertexPart_r1010011 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1010011 _ (by decide +kernel)
#print axioms AllVertexPart_r1010011
private def cert_AllVertexPart_r101010 : BernAllVtxCert := .sym
theorem AllVertexPart_r101010 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r101010 _ (by decide +kernel)
#print axioms AllVertexPart_r101010
end FourBernoulliIntervals
