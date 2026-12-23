import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r000000 : BernAllVtxCert := (.splitQ (.vertex 1995964415) (.splitZ (.vertex 1995964415) (.splitE (.splitP .sym (.vertex 1995964415)) (.vertex 1995964415))))
theorem AllVertexPart_r000000 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000000 _ (by decide +kernel)
#print axioms AllVertexPart_r000000
private def cert_AllVertexPart_r0000010 : BernAllVtxCert := (.splitZ (.vertex 1995964415) (.splitE (.splitP (.vertex 1995964415) (.vertex 1459093503)) (.vertex 1995964415)))
theorem AllVertexPart_r0000010 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0000010 _ (by decide +kernel)
#print axioms AllVertexPart_r0000010
private def cert_AllVertexPart_r0000011 : BernAllVtxCert := (.splitZ (.vertex 1995964415) (.splitE (.splitP (.vertex 1995964415) (.vertex 2130182143)) (.splitP (.vertex 1995964415) (.vertex 2130182143))))
theorem AllVertexPart_r0000011 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0000011 _ (by decide +kernel)
#print axioms AllVertexPart_r0000011
end FourBernoulliIntervals
