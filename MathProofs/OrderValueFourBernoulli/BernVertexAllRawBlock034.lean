import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100100011000000000 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031))) (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031))))
theorem AllVertexPart_r01100100011000000000 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨246290604621824,255086697644032⟩,⟨175921860444160,184717953466368⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011000000000 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011000000000
private def cert_AllVertexPart_r01100100011000000001 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r01100100011000000001 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨246290604621824,255086697644032⟩,⟨175921860444160,184717953466368⟩,⟨8796093022208,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011000000001 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011000000001
private def cert_AllVertexPart_r0110010001100000001 : BernAllVtxCert := (.vertex 351532031)
theorem AllVertexPart_r0110010001100000001 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨246290604621824,255086697644032⟩,⟨184717953466368,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100000001 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100000001
end FourBernoulliIntervals
