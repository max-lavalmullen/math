import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r00010010 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.vertex 4294967295) .sym)) (.splitP .sym (.splitQ (.vertex 4294967295) .sym)))
theorem AllVertexPart_r00010010 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00010010 _ (by decide +kernel)
#print axioms AllVertexPart_r00010010
private def cert_AllVertexPart_r00010011 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.vertex 4294967295) .sym)) (.splitP .sym (.splitQ (.vertex 4294967295) .sym)))
theorem AllVertexPart_r00010011 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00010011 _ (by decide +kernel)
#print axioms AllVertexPart_r00010011
end FourBernoulliIntervals
